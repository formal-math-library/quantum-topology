import Canon.DerivedGeometry.DG.MultilinearMap
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# Multilinear maps out of semifree dg modules

A multilinear map of dg modules out of semifree modules is the same as a value on each tuple of
generators, of the total degree, such that the differential of a value is the alternating sum of
the values with the differential applied to one of the generators.

## Main definitions and results

* `DerivedGeometry.IsGradedMultilinear`: the conditions on a multilinear map apart from that on
  the differentials.
* `DerivedGeometry.exists_isGradedMultilinear`: extension from tuples of generators.
* `DerivedGeometry.IsGradedMultilinear.eq_zero`: a map is known on tuples of generators.
* `DerivedGeometry.exists_multilinearMap`: multilinear maps of dg modules from generators.
* `DerivedGeometry.multilinearMap_ext_gen`: they are determined there.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

/-- Signs with exponents that differ by an even number are equal. -/
lemma negOnePow_congr_of_eq {m n : ℤ} (w : ℤ) (h : m = n + 2 * w) :
    (m.negOnePow : ℤ) = (n.negOnePow : ℤ) := by
  rw [(Int.negOnePow_eq_iff m n).2 ⟨w, by rw [h]; ring⟩]

namespace Koszul

variable {p : ℕ}

/-- Changing the degree at one position changes the total degree before another position only if
it comes before it. -/
lemma before_update {S : Finset (Fin p)} (a : Fin p) (d : Fin p → ℤ) {b : Fin p} (hb : b ∈ S)
    (n : ℤ) :
    before S a (Function.update d b n) = before S a d + if b < a then n - d b else 0 := by
  rw [before, before, ← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase _ _ hb,
    Finset.sum_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]]
  rw [Function.update_self]
  split_ifs <;> ring

/-- A position larger than all of `S` does not change the degree before the positions of `S`. -/
lemma before_insert_of_mem {S : Finset (Fin p)} {a b : Fin p} (ha : ∀ c ∈ S, c < a) (hb : b ∈ S)
    (d : Fin p → ℤ) : before (insert a S) b d = before S b d := by
  rw [before, Finset.sum_insert fun h => lt_irrefl a (ha a h), if_neg (ha b hb).asymm, zero_add]
  rfl

/-- The degree before a position larger than all of `S` is the total degree. -/
lemma before_insert_self {S : Finset (Fin p)} {a : Fin p} (ha : ∀ c ∈ S, c < a)
    (d : Fin p → ℤ) : before (insert a S) a d = ∑ c ∈ S, d c := by
  rw [before, Finset.sum_insert fun h => lt_irrefl a (ha a h), if_neg (lt_irrefl a), zero_add]
  exact Finset.sum_congr rfl fun c hc => if_pos (ha c hc)

/-- Changing the degree at one position of `S` changes the total degree by the difference. -/
lemma sum_update {S : Finset (Fin p)} (d : Fin p → ℤ) {b : Fin p} (hb : b ∈ S) (n : ℤ) :
    ∑ c ∈ S, Function.update d b n c = ∑ c ∈ S, d c + (n - d b) := by
  rw [Finset.sum_update_of_mem hb, ← Finset.add_sum_erase _ _ hb,
    Finset.sdiff_singleton_eq_erase]
  ring

end Koszul

variable {A B : CommDGAlgCat.{u} k}

/-- Scalars of a commutative dg algebra change places with the Koszul sign. -/
lemma smul_smul_comm_of_mem (N : DGModule B.obj) {m n : ℤ} {r s : B.obj.carrier}
    (hr : r ∈ B.obj.deg m) (hs : s ∈ B.obj.deg n) (x : N.carrier) :
    r • s • x = ((m * n).negOnePow : ℤ) • (s • r • x) := by
  rw [smul_smul, smul_smul, B.property hr hs, smul_assoc]

section Graded

variable (φ : A.obj ⟶ B.obj) {p : ℕ} (M : Fin p → DGModule A.obj) (S : Finset (Fin p))
  (N : DGModule B.obj)

/-- A function on tuples of homogeneous elements with inputs at the positions of `S` is *graded
multilinear* with shift `c` and parity `s` if it raises the total degree by `c`, depends only on
the inputs, is additive in each of them, and a scalar of degree `e` leaves the input at `a` with
the sign of `e` times the degree before `a` increased by `s`. -/
structure IsGradedMultilinear (c s : ℤ) (f : (∀ a, (M a).Homog) → N.carrier) : Prop where
  /-- The map raises the degree by `c`. -/
  mem : ∀ x, f x ∈ N.deg (∑ a ∈ S, (x a).degree + c)
  /-- The value depends only on the inputs. -/
  congr : ∀ {x y : ∀ a, (M a).Homog}, (∀ a ∈ S, x a = y a) → f x = f y
  /-- Additivity in each input. -/
  map_add : ∀ {a : Fin p}, a ∈ S → ∀ (x : ∀ b, (M b).Homog) {n : ℤ} (u v : (M a).carrier)
    (hu : u ∈ (M a).deg n) (hv : v ∈ (M a).deg n),
      f (DGModule.slot x a ⟨n, u + v, add_mem hu hv⟩) =
        f (DGModule.slot x a ⟨n, u, hu⟩) + f (DGModule.slot x a ⟨n, v, hv⟩)
  /-- Semilinearity with the Koszul sign. -/
  map_smul : ∀ {a : Fin p}, a ∈ S → ∀ (x : ∀ b, (M b).Homog) {e : ℤ} (r : A.obj.carrier)
    (hr : r ∈ A.obj.deg e),
      f (DGModule.slot x a ((x a).smul r hr)) =
        ((e * (before S a (fun b => (x b).degree) + s)).negOnePow : ℤ) • (φ.toAlgHom r • f x)

variable {φ M S N}

/-- A graded multilinear map with shift and parity zero that commutes with the differentials, as
a multilinear map of dg modules. -/
def IsGradedMultilinear.toMultilinearMap {f : (∀ a, (M a).Homog) → N.carrier}
    (hf : IsGradedMultilinear φ M S N 0 0 f)
    (hd : ∀ x, N.d (f x) = ∑ a ∈ S, ((before S a fun b => (x b).degree).negOnePow : ℤ) •
      f (DGModule.slot x a (x a).boundary)) : MultilinearMap φ M S N where
  toFun := f
  mem' x := by simpa using hf.mem x
  congr' := hf.congr
  map_add' := hf.map_add
  map_smul' ha x _ r hr := by simpa using hf.map_smul ha x r hr
  d_apply' := hd

/-- A multilinear map of dg modules is graded multilinear. -/
lemma MultilinearMap.isGradedMultilinear (f : MultilinearMap φ M S N) :
    IsGradedMultilinear φ M S N 0 0 f.toFun where
  mem x := by simpa using f.mem' x
  congr := f.congr'
  map_add := f.map_add'
  map_smul ha x _ r hr := by simpa using f.map_smul' ha x r hr

/-- The difference of two graded multilinear maps is one. -/
lemma IsGradedMultilinear.sub {c s : ℤ} {f g : (∀ a, (M a).Homog) → N.carrier}
    (hf : IsGradedMultilinear φ M S N c s f) (hg : IsGradedMultilinear φ M S N c s g) :
    IsGradedMultilinear φ M S N c s fun x => f x - g x where
  mem x := sub_mem (hf.mem x) (hg.mem x)
  congr h := by rw [hf.congr h, hg.congr h]
  map_add ha x _ u v hu hv := by rw [hf.map_add ha x u v hu hv, hg.map_add ha x u v hu hv]; abel
  map_smul ha x _ r hr := by
    rw [hf.map_smul ha x r hr, hg.map_smul ha x r hr, smul_sub, smul_sub]

end Graded

section Generators

variable {φ : A.obj ⟶ B.obj} {p : ℕ} {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)}
  {N : DGModule B.obj}

/-- The coefficients of a homogeneous element of a semifree module. -/
def SemifreeModule.coeffs {M : SemifreeModule A.obj} (x : M.toDGModule.Homog) :
    M.basis →₀ A.obj.carrier :=
  x.val

/-- The coefficient of a generator of degree `d` in an element of degree `n` has degree
`n - d`. -/
lemma SemifreeModule.coeffs_mem {M : SemifreeModule A.obj} (x : M.toDGModule.Homog)
    (i : M.basis) : SemifreeModule.coeffs x i ∈ A.obj.deg (x.degree - M.degree i) :=
  x.mem i

variable (M S) in
/-- The tuples of generators at the positions of `S`. -/
@[reducible] def Gens : Type u := ∀ a : S, (M a.1).basis

open Classical in
/-- A tuple of generators at the positions of `S`, completed by zeros. -/
noncomputable def genTuple (i : Gens M S) (a : Fin p) : ((M a).toDGModule).Homog :=
  if h : a ∈ S then (M a).gen (i ⟨a, h⟩) else ⟨0, 0, zero_mem _⟩

lemma genTuple_of_mem (i : Gens M S) {a : Fin p} (h : a ∈ S) :
    genTuple i a = (M a).gen (i ⟨a, h⟩) :=
  dif_pos h

/-- Outside `S` a tuple of generators is completed by zeros. -/
lemma genTuple_of_notMem (i : Gens M S) {a : Fin p} (h : a ∉ S) :
    genTuple i a = ⟨0, 0, zero_mem _⟩ :=
  dif_neg h

/-- The total degree of a tuple of generators. -/
lemma sum_degree_genTuple (i : Gens M S) :
    ∑ a ∈ S, (genTuple i a).degree = ∑ a : S, (M a.1).degree (i a) := by
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun a _ => congrArg DGModule.Homog.degree (genTuple_of_mem i a.2)

open Classical in
/-- A graded multilinear map that vanishes on tuples of generators is zero. -/
theorem IsGradedMultilinear.eq_zero {c s : ℤ}
    {f : (∀ a, ((M a).toDGModule).Homog) → N.carrier}
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c s f)
    (h : ∀ i : Gens M S, f (genTuple i) = 0) (x : ∀ a, ((M a).toDGModule).Homog) : f x = 0 := by
  suffices key : ∀ U : Finset (Fin p), U ⊆ S → ∀ x : ∀ a, ((M a).toDGModule).Homog,
      (∀ a ∈ S, a ∉ U → ∃ i, x a = (M a).gen i) → f x = 0 from
    key S subset_rfl x fun a ha h => absurd ha h
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ x hx
    choose i hi using fun a : S => hx a.1 a.2 (Finset.notMem_empty _)
    rw [← h i]
    exact hf.congr fun a ha => (hi ⟨a, ha⟩).trans (genTuple_of_mem i ha).symm
  | insert a U haU ih =>
    intro hU x hx
    rw [Finset.insert_subset_iff] at hU
    have hzero : ∀ (n : ℤ) (l : (M a).basis →₀ A.obj.carrier) (hl : l ∈ (M a).degSubgroup n),
        f (DGModule.slot x a ⟨n, l, hl⟩) = 0 := by
      intro n l hl
      let F : (M a).toDGModule.deg n →+ N.carrier :=
        AddMonoidHom.mk' (fun w => f (DGModule.slot x a ⟨n, w.1, w.2⟩))
          fun w w' => hf.map_add hU.1 x w.1 w'.1 w.2 w'.2
      have hsingle : ∀ (j : (M a).basis) (r : A.obj.carrier)
          (hr : r ∈ A.obj.deg (n - (M a).degree j)),
          F ⟨Finsupp.single j r, (M a).single_mem hr (sub_add_cancel _ _)⟩ = 0 := by
        intro j r hr
        let y := DGModule.slot x a ((M a).gen j)
        have hy : f y = 0 := by
          refine ih hU.2 y fun b hb hbU => ?_
          rcases eq_or_ne b a with rfl | hba
          · exact ⟨j, Function.update_self _ _ _⟩
          · obtain ⟨i, hi⟩ := hx b hb (by simp [hba, hbU])
            exact ⟨i, (Function.update_of_ne hba _ _).trans hi⟩
        have e : DGModule.slot y a ((y a).smul r hr) =
            DGModule.slot x a ⟨n, Finsupp.single j r,
              (M a).single_mem hr (sub_add_cancel _ _)⟩ := by
          rw [show y a = (M a).gen j from Function.update_self _ _ _, DGModule.slot,
            show y = Function.update x a ((M a).gen j) from rfl, Function.update_idem]
          refine congrArg (Function.update x a) (DGModule.Homog.ext (sub_add_cancel _ _) ?_)
          change r • Finsupp.single j (1 : A.obj.carrier) = Finsupp.single j r
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        change f _ = 0
        rw [← e, hf.map_smul hU.1 y r hr, hy, smul_zero, smul_zero]
      have hdec : (⟨l, hl⟩ : (M a).toDGModule.deg n) = ∑ j ∈ l.support,
          ⟨Finsupp.single j (l j), (M a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
        refine Subtype.ext ?_
        rw [AddSubgroup.val_finsetSum]
        exact l.sum_single.symm
      change F ⟨l, hl⟩ = 0
      rw [hdec, map_sum]
      exact Finset.sum_eq_zero fun j _ => hsingle j (l j) (hl j)
    rw [← hzero (x a).degree (x a).val (x a).mem]
    exact congrArg f (Function.update_eq_self a x).symm

/-- The function extending a family of graded multilinear maps indexed by the generators at a
new last position `a`. -/
noncomputable def insertValue (φ : A.obj ⟶ B.obj) (a : Fin p) (S : Finset (Fin p))
    (F : (M a).basis → (∀ b, ((M b).toDGModule).Homog) → N.carrier)
    (x : ∀ b, ((M b).toDGModule).Homog) : N.carrier :=
  (SemifreeModule.coeffs (x a)).sum fun i r =>
    ((((x a).degree - (M a).degree i) * ∑ b ∈ S, (x b).degree).negOnePow : ℤ) •
      (φ.toAlgHom r • F i x)

/-- Extending to a new last position keeps the map graded multilinear. -/
theorem isGradedMultilinear_insertValue {a : Fin p} (ha : ∀ b ∈ S, b < a) {c : ℤ}
    {F : (M a).basis → (∀ b, ((M b).toDGModule).Homog) → N.carrier}
    (hF : ∀ i, IsGradedMultilinear φ (fun b => (M b).toDGModule) S N (c + (M a).degree i) 0
      (F i)) :
    IsGradedMultilinear φ (fun b => (M b).toDGModule) (insert a S) N c 0
      (insertValue φ a S F) := by
  have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {b} hb x n u v hu hv => ?_,
    fun {b} hb x e r hr => ?_⟩
  · rw [Finset.sum_insert haS]
    refine sum_mem fun i _ => zsmul_mem ?_ _
    have h := N.smul_mem (φ.map_mem (SemifreeModule.coeffs_mem (x a) i)) ((hF i).mem x)
    convert h using 2
    ring
  · have hS : ∀ b ∈ S, x b = y b := fun b hb => h b (Finset.mem_insert_of_mem hb)
    simp only [insertValue, h a (Finset.mem_insert_self a S),
      Finset.sum_congr rfl fun b hb => congrArg DGModule.Homog.degree (hS b hb)]
    exact Finsupp.sum_congr fun i _ => by rw [(hF i).congr hS]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · have hc : ∀ z : (M b).toDGModule.Homog, ∀ i,
          F i (DGModule.slot x b z) = F i x := fun z i =>
        (hF i).congr fun l hl => Function.update_of_ne (ha l hl).ne _ _
      have hs : ∀ z : (M b).toDGModule.Homog,
          ∑ l ∈ S, (DGModule.slot x b z l).degree = ∑ l ∈ S, (x l).degree := fun z =>
        Finset.sum_congr rfl fun l hl => by simp [(ha l hl).ne]
      simp only [insertValue, hc, hs, DGModule.slot, Function.update_self]
      exact Finsupp.sum_add_index' (fun i => by simp)
        fun i r r' => by rw [map_add, add_smul, smul_add]
    · have hba : a ≠ b := (ha b hb).ne'
      have hd : ∀ w : (M b).toDGModule.carrier, ∀ hw : w ∈ (M b).toDGModule.deg n,
          ∑ l ∈ S, (DGModule.slot x b ⟨n, w, hw⟩ l).degree =
            ∑ l ∈ S, (x l).degree + (n - (x b).degree) := fun w hw => by
        rw [show (fun l => (DGModule.slot x b ⟨n, w, hw⟩ l).degree) = _ from
          DGModule.degree_slot x b _, Koszul.sum_update _ hb]
      simp only [insertValue, hd, DGModule.slot, Function.update_of_ne hba]
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun i _ => by
        rw [← smul_add, ← smul_add]
        congr 2
        exact (hF i).map_add hb x u v hu hv
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · have hc : ∀ z : (M b).toDGModule.Homog, ∀ i,
          F i (DGModule.slot x b z) = F i x := fun z i =>
        (hF i).congr fun l hl => Function.update_of_ne (ha l hl).ne _ _
      have hs : ∀ z : (M b).toDGModule.Homog,
          ∑ l ∈ S, (DGModule.slot x b z l).degree = ∑ l ∈ S, (x l).degree := fun z =>
        Finset.sum_congr rfl fun l hl => by simp [(ha l hl).ne]
      simp only [insertValue, hc, hs, DGModule.slot, Function.update_self, before_insert_self ha,
        add_zero, DGModule.Homog.smul_degree]
      change (r • SemifreeModule.coeffs (x b)).sum _ = _
      rw [Finsupp.sum_smul_index' (fun i => by simp), Finsupp.smul_sum, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [smul_eq_mul, map_mul, mul_smul, smul_comm (φ.toAlgHom r)
        (((((x b).degree - (M b).degree i) * ∑ l ∈ S, (x l).degree).negOnePow : ℤ)),
        sign_smul_smul]
      congr 1
      exact negOnePow_congr_of_eq 0 (by ring)
    · have hba : a ≠ b := (ha b hb).ne'
      have hd : ∑ l ∈ S, (DGModule.slot x b ((x b).smul r hr) l).degree =
          ∑ l ∈ S, (x l).degree + e := by
        rw [show (fun l => (DGModule.slot x b ((x b).smul r hr) l).degree) = _ from
          DGModule.degree_slot x b _, Koszul.sum_update _ hb, DGModule.Homog.smul_degree]
        ring
      simp only [insertValue, hd, DGModule.slot, Function.update_of_ne hba,
        before_insert_of_mem ha hb, add_zero]
      rw [Finsupp.smul_sum, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [(hF i).map_smul hb x r hr, add_zero, smul_comm (φ.toAlgHom (_ : A.obj.carrier))
        (((e * before S b fun l => (x l).degree).negOnePow : ℤ)), sign_smul_smul,
        smul_smul_comm_of_mem N (φ.map_mem (SemifreeModule.coeffs_mem (x a) i))
          (φ.map_mem hr), sign_smul_smul,
        smul_comm (φ.toAlgHom r)
          (((((x a).degree - (M a).degree i) * ∑ l ∈ S, (x l).degree).negOnePow : ℤ)),
        sign_smul_smul]
      congr 1
      exact negOnePow_congr_of_eq (((x a).degree - (M a).degree i) * e) (by ring)

/-- Every value on the tuples of generators, of the total degree shifted by `c`, extends to a
graded multilinear map. -/
theorem exists_isGradedMultilinear (φ : A.obj ⟶ B.obj) (S : Finset (Fin p)) (N : DGModule B.obj) :
    ∀ (c : ℤ) (w : Gens M S → N.carrier),
      (∀ i, w i ∈ N.deg (∑ a : S, (M a.1).degree (i a) + c)) →
      ∃ f : (∀ a, ((M a).toDGModule).Homog) → N.carrier,
        IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c 0 f ∧
          ∀ i, f (genTuple i) = w i := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro c w hw
    refine ⟨fun _ => w fun a => absurd a.2 (Finset.notMem_empty _),
      ⟨fun x => ?_, fun _ => rfl, fun ha => absurd ha (Finset.notMem_empty _),
        fun ha => absurd ha (Finset.notMem_empty _)⟩, fun i => ?_⟩
    · simpa using hw _
    · exact congrArg w (funext fun a => absurd a.2 (Finset.notMem_empty _))
  | insert a S ha ih =>
    intro c w hw
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    let ext' (i : (M a).basis) (j : Gens M S) : Gens M (insert a S) := fun b =>
      if h : b.1 = a then cast (by rw [h]) i
      else j ⟨b.1, (Finset.mem_insert.1 b.2).resolve_left h⟩
    have hext : ∀ (i : (M a).basis) (j : Gens M S),
        ∑ b : (insert a S : Finset _), (M b.1).degree (ext' i j b) =
          (M a).degree i + ∑ b : S, (M b.1).degree (j b) := by
      intro i j
      rw [← sum_degree_genTuple (ext' i j), ← sum_degree_genTuple j, Finset.sum_insert haS,
        genTuple_of_mem _ (Finset.mem_insert_self a S)]
      congr 1
      · simp [ext', SemifreeModule.gen]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [genTuple_of_mem _ (Finset.mem_insert_of_mem hb), genTuple_of_mem _ hb]
        simp [ext', (ha b hb).ne]
    choose F hF hFv using fun i : (M a).basis => ih (c + (M a).degree i) (fun j => w (ext' i j))
      fun j => by
        have h := hw (ext' i j)
        rw [hext] at h
        convert h using 2
        ring
    refine ⟨insertValue φ a S F, isGradedMultilinear_insertValue ha hF, fun i => ?_⟩
    have hga : SemifreeModule.coeffs (genTuple i a) =
        Finsupp.single (i ⟨a, Finset.mem_insert_self a S⟩) 1 := by
      rw [genTuple_of_mem i (Finset.mem_insert_self a S)]
      rfl
    have hgd : (genTuple i a).degree = (M a).degree (i ⟨a, Finset.mem_insert_self a S⟩) := by
      rw [genTuple_of_mem i (Finset.mem_insert_self a S)]
      rfl
    rw [insertValue, hga, Finsupp.sum_single_index (by simp), map_one, one_smul, hgd, sub_self,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    let j : Gens M S := fun b => i ⟨b.1, Finset.mem_insert_of_mem b.2⟩
    rw [(hF _).congr (x := genTuple i) (y := genTuple j) fun b hb => by
      rw [genTuple_of_mem i (Finset.mem_insert_of_mem hb), genTuple_of_mem j hb], hFv]
    refine congrArg w (funext fun b => ?_)
    obtain ⟨b, hb⟩ := b
    by_cases h : b = a
    · subst h
      simp [ext']
    · simp [ext', h, j]

section Derivation

variable {M : Fin p → DGModule A.obj} (dN : N.carrier →+ N.carrier)

/-- The differential of the values of a graded multilinear map minus its values with the
differential applied to one input. -/
def multilinearDefect (S : Finset (Fin p)) (f : (∀ a, (M a).Homog) → N.carrier)
    (x : ∀ a, (M a).Homog) : N.carrier :=
  dN (f x) - ∑ a ∈ S, ((before S a fun b => (x b).degree).negOnePow : ℤ) •
    f (DGModule.slot x a (x a).boundary)

/-- The defect of a graded multilinear map with the differentials is graded multilinear. -/
theorem IsGradedMultilinear.multilinearDefect {c : ℤ} {f : (∀ a, (M a).Homog) → N.carrier}
    (hf : IsGradedMultilinear φ M S N c 0 f)
    (hmem : ∀ {n : ℤ} {v : N.carrier}, v ∈ N.deg n → dN v ∈ N.deg (n - 1))
    (hd : ∀ {m : ℤ} {b : B.obj.carrier} (v : N.carrier), b ∈ B.obj.deg m →
      dN (b • v) = B.obj.d b • v + (m.negOnePow : ℤ) • (b • dN v)) :
    IsGradedMultilinear φ M S N (c - 1) 1 (DerivedGeometry.multilinearDefect dN S f) := by
  classical
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {a} ha x n u v hu hv => ?_,
    fun {a} ha x e r hr => ?_⟩
  · refine sub_mem ?_ (sum_mem fun a ha => zsmul_mem ?_ _)
    · rw [← add_sub_assoc]
      exact hmem (hf.mem x)
    · have h := hf.mem (DGModule.slot x a (x a).boundary)
      rw [show (fun b => (DGModule.slot x a (x a).boundary b).degree) = _ from
        DGModule.degree_slot x a _, Koszul.sum_update _ ha, DGModule.Homog.boundary_degree] at h
      convert h using 2
      ring
  · simp only [DerivedGeometry.multilinearDefect, hf.congr h]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    · exact congrArg Units.val (congrArg Int.negOnePow (Finset.sum_congr rfl fun b hb => by
        simp only [h b hb]))
    · refine hf.congr fun b hb => ?_
      rcases eq_or_ne b a with rfl | hba
      · simp [h b hb]
      · simp [hba, h b hb]
  · simp only [DerivedGeometry.multilinearDefect]
    rw [hf.map_add ha x u v hu hv, _root_.map_add, sub_add_sub_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [DGModule.degree_slot]
    rw [← smul_add]
    congr 1
    rcases eq_or_ne b a with rfl | hba
    · simp only [DGModule.slot, Function.update_self, Function.update_idem]
      have hbd : (⟨n, u + v, add_mem hu hv⟩ : (M b).Homog).boundary =
          ⟨n - 1, (M b).d u + (M b).d v, add_mem ((M b).d_mem hu) ((M b).d_mem hv)⟩ :=
        DGModule.Homog.ext rfl ((M b).d.map_add u v)
      rw [hbd]
      exact hf.map_add hb x ((M b).d u) ((M b).d v) ((M b).d_mem hu) ((M b).d_mem hv)
    · simp only [DGModule.slot, Function.update_of_ne hba, Function.update_comm hba.symm]
      exact hf.map_add ha _ u v hu hv
  · set β := before S a fun b => (x b).degree with hβ
    have hbefore : ∀ b, before S b (fun l => (DGModule.slot x a ((x a).smul r hr) l).degree) =
        before S b (fun l => (x l).degree) + if a < b then e else 0 := fun b => by
      rw [DGModule.degree_slot, before_update b _ ha, DGModule.Homog.smul_degree,
        add_sub_cancel_right]
    have key : ∀ b ∈ S, ((before S b fun l =>
          (DGModule.slot x a ((x a).smul r hr) l).degree).negOnePow : ℤ) •
        f (DGModule.slot (DGModule.slot x a ((x a).smul r hr)) b
          (DGModule.slot x a ((x a).smul r hr) b).boundary) =
        ((e * (β + 1)).negOnePow : ℤ) • (φ.toAlgHom r •
          (((before S b fun l => (x l).degree).negOnePow : ℤ) •
            f (DGModule.slot x b (x b).boundary))) +
          if b = a then ((e * β).negOnePow : ℤ) • (φ.toAlgHom (A.obj.d r) • f x) else 0 := by
      intro b hb
      rw [hbefore, smul_comm (φ.toAlgHom r)
        (((before S b fun l => (x l).degree).negOnePow : ℤ)), sign_smul_smul]
      rcases eq_or_ne b a with rfl | hba
      · rw [if_neg (lt_irrefl b), add_zero, if_pos rfl]
        simp only [DGModule.slot, Function.update_self, Function.update_idem]
        let x' := DGModule.slot x b (x b).boundary
        have e1 : ((x b).smul r hr).boundary = ⟨e + (x b).degree - 1,
            A.obj.d r • (x b).val + (e.negOnePow : ℤ) • (r • (M b).d (x b).val),
            add_mem
              (by
                rw [show e + (x b).degree - 1 = e - 1 + (x b).degree by ring]
                exact (M b).smul_mem (A.obj.d_mem hr) (x b).mem)
              (zsmul_mem (by
                rw [show e + (x b).degree - 1 = e + ((x b).degree - 1) by ring]
                exact (M b).smul_mem hr ((M b).d_mem (x b).mem)) _)⟩ :=
          DGModule.Homog.ext rfl ((M b).d_smul _ hr)
        have hm1 : A.obj.d r • (x b).val ∈ (M b).deg (e + (x b).degree - 1) := by
          rw [show e + (x b).degree - 1 = e - 1 + (x b).degree by ring]
          exact (M b).smul_mem (A.obj.d_mem hr) (x b).mem
        have hm2 : (e.negOnePow : ℤ) • (r • (M b).d (x b).val) ∈
            (M b).deg (e + (x b).degree - 1) := by
          refine zsmul_mem ?_ _
          rw [show e + (x b).degree - 1 = e + ((x b).degree - 1) by ring]
          exact (M b).smul_mem hr ((M b).d_mem (x b).mem)
        rw [e1]
        refine (congrArg _ (hf.map_add hb x _ _ hm1 hm2)).trans ?_
        have h1 : DGModule.slot x b ⟨e + (x b).degree - 1, A.obj.d r • (x b).val,
            by
              rw [show e + (x b).degree - 1 = e - 1 + (x b).degree by ring]
              exact (M b).smul_mem (A.obj.d_mem hr) (x b).mem⟩ =
            DGModule.slot x b ((x b).smul (A.obj.d r) (A.obj.d_mem hr)) :=
          congrArg (Function.update x b) (DGModule.Homog.ext
            (by simp only [DGModule.Homog.smul_degree]; ring) rfl)
        have h2 : DGModule.slot x b ⟨e + (x b).degree - 1,
            (e.negOnePow : ℤ) • (r • (M b).d (x b).val),
            zsmul_mem (by
              rw [show e + (x b).degree - 1 = e + ((x b).degree - 1) by ring]
              exact (M b).smul_mem hr ((M b).d_mem (x b).mem)) _⟩ =
            DGModule.slot x' b ((x' b).smul ((e.negOnePow : ℤ) • r) (zsmul_mem hr _)) := by
          simp only [x', DGModule.slot, Function.update_self, Function.update_idem]
          exact congrArg (Function.update x b) (DGModule.Homog.ext
            (by simp only [DGModule.Homog.smul_degree, DGModule.Homog.boundary_degree]; ring)
            (smul_assoc _ r _).symm)
        have hx' : before S b (fun l => (x' l).degree) = β := by
          simp only [x', DGModule.degree_slot, before_update b _ hb, if_neg (lt_irrefl b),
            add_zero, hβ]
        rw [h1, h2, hf.map_smul hb, hf.map_smul hb x' _ (zsmul_mem hr _), hx', add_zero,
          map_zsmul, smul_assoc, sign_smul_smul, smul_add, sign_smul_smul, sign_smul_smul,
          add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · congr 1
          exact negOnePow_congr_of_eq 0 (by ring)
        · congr 1
          exact negOnePow_congr_of_eq 0 (by ring)
      · rw [if_neg hba, add_zero]
        simp only [DGModule.slot, Function.update_of_ne hba, Function.update_comm hba.symm]
        let x' := DGModule.slot x b (x b).boundary
        have hxa : x' a = x a := Function.update_of_ne hba.symm _ _
        have hx' : before S a (fun l => (x' l).degree) = β - if b < a then 1 else 0 := by
          simp only [x', DGModule.degree_slot, before_update a _ hb,
            DGModule.Homog.boundary_degree, hβ]
          split_ifs <;> ring
        have h := hf.map_smul ha x' r hr
        rw [hxa, hx'] at h
        simp only [x', DGModule.slot] at h
        rw [h, sign_smul_smul]
        congr 1
        rcases lt_or_gt_of_ne hba with hlt | hlt
        · rw [if_pos hlt, if_neg hlt.asymm]
          exact negOnePow_congr_of_eq (-e) (by ring)
        · rw [if_neg hlt.asymm, if_pos hlt]
          exact negOnePow_congr_of_eq 0 (by ring)
    simp only [DerivedGeometry.multilinearDefect]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' S a, if_pos ha,
      hf.map_smul ha x r hr, add_zero, map_zsmul, hd _ (φ.map_mem hr), smul_add, sign_smul_smul,
      ← φ.map_d, ← Finset.smul_sum, ← Finset.smul_sum, smul_sub, smul_sub,
      show ((e * β + e).negOnePow : ℤ) = ((e * (β + 1)).negOnePow : ℤ) from
        negOnePow_congr_of_eq 0 (by ring)]
    abel

end Derivation

/-- A multilinear map of dg modules out of semifree modules is given by values on the tuples of
generators that satisfy the rule for the differential there. -/
theorem exists_multilinearMap (φ : A.obj ⟶ B.obj) (S : Finset (Fin p)) (N : DGModule B.obj)
    (w : Gens M S → N.carrier) (hw : ∀ i, w i ∈ N.deg (∑ a : S, (M a.1).degree (i a)))
    (hd : ∀ f : (∀ a, ((M a).toDGModule).Homog) → N.carrier,
      IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 0 f →
      (∀ i, f (genTuple i) = w i) → ∀ i : Gens M S,
      N.d (w i) = ∑ a ∈ S, ((before S a fun b => (genTuple i b).degree).negOnePow : ℤ) •
        f (DGModule.slot (genTuple i) a (genTuple i a).boundary)) :
    ∃ g : MultilinearMap φ (fun a => (M a).toDGModule) S N, ∀ i, g.toFun (genTuple i) = w i := by
  obtain ⟨f, hf, hfw⟩ := exists_isGradedMultilinear φ S N 0 w (fun i => by simpa using hw i)
  refine ⟨hf.toMultilinearMap fun x => sub_eq_zero.1 ?_, hfw⟩
  exact (hf.multilinearDefect N.d N.d_mem N.d_smul).eq_zero
    (fun i => sub_eq_zero.2 (by rw [hfw]; exact hd f hf hfw i)) x

/-- Multilinear maps out of semifree modules that agree on tuples of generators are equal. -/
theorem multilinearMap_ext_gen {f g : MultilinearMap φ (fun a => (M a).toDGModule) S N}
    (h : ∀ i : Gens M S, f.toFun (genTuple i) = g.toFun (genTuple i)) : f = g :=
  MultilinearMap.ext fun x => sub_eq_zero.1
    ((f.isGradedMultilinear.sub g.isGradedMultilinear).eq_zero
      (fun i => sub_eq_zero.2 (h i)) x)

end Generators

end DerivedGeometry
