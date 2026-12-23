import Canon.RingTheory.Prism.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# The product of two prisms

For prisms `(B, J)` and `(C, K)` the ring `B × C` with the componentwise δ-structure and the ideal
`J × K` is a prism, bounded if both are, and it is the product in the category of prisms.
-/

open CategoryTheory TensorProduct

universe u

namespace ComplementaryLemmas.PrismProduct

section Invertible

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- A functional `f` on an ideal satisfies `f(x) y = f(y) x`. -/
lemma dual_smul_comm (f : Module.Dual R I) (x y : I) : f x • y = f y • x := by
  refine Subtype.ext ?_
  have h : f ((y : R) • x) = f ((x : R) • y) := congrArg f (Subtype.ext (mul_comm _ _))
  rw [map_smul, map_smul] at h
  exact (mul_comm _ _).trans (h.trans (mul_comm _ _))

/-- Contraction of functionals on an ideal with its elements is symmetric: `⟨s⟩ t = ⟨t⟩ s`. -/
lemma contractLeft_smul_comm (s t : Module.Dual R I ⊗[R] I) :
    contractLeft R I s • t = contractLeft R I t • s := by
  induction s with
  | zero => simp
  | add s s' hs hs' => rw [map_add, add_smul, smul_add, hs, hs']
  | tmul g x =>
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [map_add, add_smul, smul_add, ht, ht']
    | tmul f y =>
      have h : g y • f = f y • g := by
        ext z
        have hz := congrArg f (dual_smul_comm g y z)
        rw [map_smul, map_smul] at hz
        exact hz.trans (mul_comm _ _)
      rw [contractLeft_apply, contractLeft_apply, ← TensorProduct.tmul_smul, dual_smul_comm g x y,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', h, ← TensorProduct.smul_tmul']

/-- An ideal whose functionals generate the unit ideal is an invertible module. -/
theorem invertible_of_surjective (h : Function.Surjective (contractLeft R I)) :
    Module.Invertible R I := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, h⟩
  obtain ⟨s, hs⟩ := h 1
  rw [← one_smul R t, ← hs, contractLeft_smul_comm, ht, zero_smul]

end Invertible

variable {p : ℕ}

/-- The δ-structure on a product of two δ-rings, componentwise. -/
def prodDelta {B C : Type*} [CommRing B] [CommRing C] (D : DeltaStructure p B)
    (E : DeltaStructure p C) : DeltaStructure p (B × C) where
  delta x := (D.delta x.1, E.delta x.2)
  delta_zero := Prod.ext D.delta_zero E.delta_zero
  delta_one := Prod.ext D.delta_one E.delta_one
  delta_mul x y := Prod.ext (D.delta_mul x.1 y.1) (E.delta_mul x.2 y.2)
  delta_add x y := by
    refine Prod.ext ((D.delta_add x.1 y.1).trans ?_) ((E.delta_add x.2 y.2).trans ?_) <;>
      simp [DeltaStructure.binomialCorrection, Prod.fst_sum, Prod.snd_sum]

/-- The product of two δ-pairs: the ring `B × C` with the ideal `J × K`. -/
def prodPair (P Q : DeltaPair.{u} p) : DeltaPair.{u} p where
  carrier := P.carrier × Q.carrier
  delta := prodDelta P.delta Q.delta
  ideal := P.ideal.prod Q.ideal

section ProductIdeal

variable {B C : Type*} [CommRing B] [CommRing C] (J : Ideal B) (K : Ideal C)

/-- A functional on `J`, as a functional on `J × K` with values in `B × 0`. -/
def dualFst {J : Ideal B} (f : Module.Dual B J) : Module.Dual (B × C) (J.prod K) where
  toFun z := (f ⟨z.1.1, z.2.1⟩, 0)
  map_add' x y := Prod.ext (f.map_add ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩) (add_zero 0).symm
  map_smul' r x := Prod.ext (f.map_smul r.1 ⟨x.1.1, x.2.1⟩) (mul_zero r.2).symm

/-- A functional on `K`, as a functional on `J × K` with values in `0 × C`. -/
def dualSnd {K : Ideal C} (f : Module.Dual C K) : Module.Dual (B × C) (J.prod K) where
  toFun z := (0, f ⟨z.1.2, z.2.2⟩)
  map_add' x y := Prod.ext (add_zero 0).symm (f.map_add ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩)
  map_smul' r x := Prod.ext (mul_zero r.1).symm (f.map_smul r.2 ⟨x.1.2, x.2.2⟩)

/-- The product of two invertible ideals is an invertible ideal of the product ring. -/
lemma invertible_prod [Module.Invertible B J] [Module.Invertible C K] :
    Module.Invertible (B × C) (J.prod K) := by
  refine invertible_of_surjective (LinearMap.range_eq_top.1 ?_)
  have hB (t : Module.Dual B J ⊗[B] J) :
      (contractLeft B J t, 0) ∈ LinearMap.range (contractLeft (B × C) (J.prod K)) := by
    induction t with
    | zero => exact Submodule.zero_mem _
    | add t t' ht ht' => simpa using Submodule.add_mem _ ht ht'
    | tmul f x => exact ⟨dualFst K f ⊗ₜ ⟨(x, 0), x.2, K.zero_mem⟩, rfl⟩
  have hC (t : Module.Dual C K ⊗[C] K) :
      (0, contractLeft C K t) ∈ LinearMap.range (contractLeft (B × C) (J.prod K)) := by
    induction t with
    | zero => exact Submodule.zero_mem _
    | add t t' ht ht' => simpa using Submodule.add_mem _ ht ht'
    | tmul f x => exact ⟨dualSnd J f ⊗ₜ ⟨(0, x), J.zero_mem, x.2⟩, rfl⟩
  obtain ⟨s, hs⟩ := (Module.Invertible.bijective (R := B) (M := J)).2 1
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := C) (M := K)).2 1
  have h := Submodule.add_mem _ (hB s) (hC t)
  rw [hs, ht, Prod.mk_add_mk, add_zero, zero_add] at h
  exact (Ideal.eq_top_iff_one _).2 h

end ProductIdeal

/-- The elements `b` with `(b, 0)` in a given ideal of the product ring. -/
def sliceFst {B C : Type*} [CommRing B] [CommRing C] (S : Ideal (B × C)) : Ideal B where
  carrier := {b | (b, 0) ∈ S}
  add_mem' {a b} ha hb := by simpa using S.add_mem ha hb
  zero_mem' := S.zero_mem
  smul_mem' c b hb := by simpa using S.mul_mem_left (c, 0) hb

/-- The elements `c` with `(0, c)` in a given ideal of the product ring. -/
def sliceSnd {B C : Type*} [CommRing B] [CommRing C] (S : Ideal (B × C)) : Ideal C where
  carrier := {c | (0, c) ∈ S}
  add_mem' {a b} ha hb := by simpa using S.add_mem ha hb
  zero_mem' := S.zero_mem
  smul_mem' c b hb := by simpa using S.mul_mem_left (0, c) hb

/-- The first projection carries `(p, J × K)` into `(p, J)`. -/
lemma map_adicIdeal_fst (P Q : DeltaPair.{u} p) {f : P.carrier × Q.carrier}
    (hf : f ∈ (prodPair P Q).adicIdeal) : f.1 ∈ P.adicIdeal := by
  have h : (prodPair P Q).adicIdeal ≤ P.adicIdeal.comap (RingHom.fst P.carrier Q.carrier) :=
    sup_le (Ideal.span_le.2 (Set.singleton_subset_iff.2
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))) fun _ hx => Ideal.mem_sup_right hx.1
  exact h hf

/-- The second projection carries `(p, J × K)` into `(p, K)`. -/
lemma map_adicIdeal_snd (P Q : DeltaPair.{u} p) {f : P.carrier × Q.carrier}
    (hf : f ∈ (prodPair P Q).adicIdeal) : f.2 ∈ Q.adicIdeal := by
  have h : (prodPair P Q).adicIdeal ≤ Q.adicIdeal.comap (RingHom.snd P.carrier Q.carrier) :=
    sup_le (Ideal.span_le.2 (Set.singleton_subset_iff.2
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))) fun _ hx => Ideal.mem_sup_right hx.2
  exact h hf

/-- The product of two prisms is a prism. -/
theorem isPrism_prodPair {P Q : DeltaPair.{u} p} (hP : P.IsPrism) (hQ : Q.IsPrism) :
    (prodPair P Q).IsPrism where
  invertible := by
    have := hP.invertible
    have := hQ.invertible
    exact invertible_prod P.ideal Q.ideal
  derivedComplete f hf := by
    have h1 : f.1 ∈ P.adicIdeal := map_adicIdeal_fst P Q hf
    have h2 : f.2 ∈ Q.adicIdeal := map_adicIdeal_snd P Q hf
    refine ⟨fun x y h => funext fun n => Prod.ext ?_ ?_, fun z => ?_⟩
    · exact congrFun ((hP.derivedComplete f.1 h1).1 (a₁ := fun n => (x n).1)
        (a₂ := fun n => (y n).1) (funext fun n => congrArg Prod.fst (congrFun h n))) n
    · exact congrFun ((hQ.derivedComplete f.2 h2).1 (a₁ := fun n => (x n).2)
        (a₂ := fun n => (y n).2) (funext fun n => congrArg Prod.snd (congrFun h n))) n
    · obtain ⟨u, hu⟩ := (hP.derivedComplete f.1 h1).2 fun n => (z n).1
      obtain ⟨v, hv⟩ := (hQ.derivedComplete f.2 h2).2 fun n => (z n).2
      exact ⟨fun n => (u n, v n), funext fun n => Prod.ext (congrFun hu n) (congrFun hv n)⟩
  mem_sup_frobenius := by
    let S : Ideal (P.carrier × Q.carrier) := P.ideal.prod Q.ideal ⊔
      Ideal.span ((prodDelta P.delta Q.delta).frobenius '' P.ideal.prod Q.ideal)
    have hB : P.ideal ⊔ Ideal.span (P.delta.frobenius '' P.ideal) ≤ sliceFst S := by
      refine sup_le (fun j hj => Ideal.mem_sup_left ⟨hj, Q.ideal.zero_mem⟩) (Ideal.span_le.2 ?_)
      rintro _ ⟨j, hj, rfl⟩
      have h := S.mul_mem_left (1, 0) (Ideal.mem_sup_right (Ideal.subset_span
        ⟨(j, 0), ⟨hj, Q.ideal.zero_mem⟩, rfl⟩))
      have e : (1, 0) * (prodDelta P.delta Q.delta).frobenius (j, 0) = (P.delta.frobenius j, 0) :=
        Prod.ext (one_mul _) (zero_mul _)
      rwa [e] at h
    have hC : Q.ideal ⊔ Ideal.span (Q.delta.frobenius '' Q.ideal) ≤ sliceSnd S := by
      refine sup_le (fun j hj => Ideal.mem_sup_left ⟨P.ideal.zero_mem, hj⟩) (Ideal.span_le.2 ?_)
      rintro _ ⟨j, hj, rfl⟩
      have h := S.mul_mem_left (0, 1) (Ideal.mem_sup_right (Ideal.subset_span
        ⟨(0, j), ⟨P.ideal.zero_mem, hj⟩, rfl⟩))
      have e : (0, 1) * (prodDelta P.delta Q.delta).frobenius (0, j) = (0, Q.delta.frobenius j) :=
        Prod.ext (zero_mul _) (one_mul _)
      rwa [e] at h
    have h := S.add_mem (hB hP.mem_sup_frobenius) (hC hQ.mem_sup_frobenius)
    rwa [Prod.mk_add_mk, add_zero, zero_add] at h

/-- The product of two prisms. -/
def prod (P Q : Prism.{u} p) : Prism.{u} p where
  toDeltaPair := prodPair P.toDeltaPair Q.toDeltaPair
  isPrism := isPrism_prodPair P.isPrism Q.isPrism

/-- The first projection is a map of prisms. -/
def fst (P Q : Prism.{u} p) : prod P Q ⟶ P where
  toRingHom := RingHom.fst P.carrier Q.carrier
  map_delta' _ := rfl
  map_ideal := Ideal.map_le_iff_le_comap.2 fun _ hx => hx.1

/-- The second projection is a map of prisms. -/
def snd (P Q : Prism.{u} p) : prod P Q ⟶ Q where
  toRingHom := RingHom.snd P.carrier Q.carrier
  map_delta' _ := rfl
  map_ideal := Ideal.map_le_iff_le_comap.2 fun _ hx => hx.2

/-- The map to the product given by its two components. -/
def lift {A P Q : Prism.{u} p} (f : A ⟶ P) (g : A ⟶ Q) : A ⟶ prod P Q where
  toRingHom := f.toRingHom.prod g.toRingHom
  map_delta' x := Prod.ext (f.map_delta' x) (g.map_delta' x)
  map_ideal := Ideal.map_le_iff_le_comap.2 fun _ hx =>
    ⟨f.map_ideal (Ideal.mem_map_of_mem _ hx), g.map_ideal (Ideal.mem_map_of_mem _ hx)⟩

/-- Maps to the product with the same components are equal. -/
lemma hom_ext {A P Q : Prism.{u} p} {f g : A ⟶ prod P Q} (h1 : f ≫ fst P Q = g ≫ fst P Q)
    (h2 : f ≫ snd P Q = g ≫ snd P Q) : f = g := by
  have h (x : A.carrier) : f.toRingHom x = g.toRingHom x :=
    Prod.ext (congrArg (fun m : A ⟶ P => m.toRingHom x) h1)
      (congrArg (fun m : A ⟶ Q => m.toRingHom x) h2)
  rcases f with ⟨⟨f, _⟩, _⟩
  rcases g with ⟨⟨g, _⟩, _⟩
  obtain rfl : f = g := RingHom.ext h
  rfl

/-- The product of two prisms is their product in the category of prisms. -/
def isLimit (P Q : Prism.{u} p) : Limits.IsLimit (Limits.BinaryFan.mk (fst P Q) (snd P Q)) :=
  Limits.BinaryFan.isLimitMk (fun s => lift s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    fun _ _ h1 h2 => hom_ext h1 h2

/-- Boundedness in terms of elements: `p^k x ∈ I` for some `k` implies `p^n x ∈ I`. -/
lemma isBounded_iff {P : Prism.{u} p} :
    P.IsBounded ↔ ∃ n : ℕ, ∀ x : P.carrier, (∃ k : ℕ, (p : P.carrier) ^ k * x ∈ P.ideal) →
      (p : P.carrier) ^ n * x ∈ P.ideal := by
  have h (n : ℕ) (x : P.carrier) : (p : P.carrier ⧸ P.ideal) ^ n * Ideal.Quotient.mk P.ideal x = 0 ↔
      (p : P.carrier) ^ n * x ∈ P.ideal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast]
  refine exists_congr fun n => ⟨fun H x hx => ?_, fun H x => ?_⟩
  · exact (h n x).1 (H _ (hx.imp fun k => (h k x).2))
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun hx => (h n x).2 (H x (hx.imp fun k => (h k x).1))

/-- The product of two bounded prisms is bounded. -/
theorem isBounded_prod {P Q : Prism.{u} p} (hP : P.IsBounded) (hQ : Q.IsBounded) :
    (prod P Q).IsBounded := by
  rw [isBounded_iff] at hP hQ ⊢
  obtain ⟨m, hm⟩ := hP
  obtain ⟨n, hn⟩ := hQ
  refine ⟨m + n, fun x hx => ⟨?_, ?_⟩⟩
  · have h := P.ideal.mul_mem_left ((p : P.carrier) ^ n) (hm x.1 (hx.imp fun _ h => h.1))
    rw [← mul_assoc, ← pow_add, add_comm] at h
    exact h
  · have h := Q.ideal.mul_mem_left ((p : Q.carrier) ^ m) (hn x.2 (hx.imp fun _ h => h.2))
    rw [← mul_assoc, ← pow_add] at h
    exact h

end ComplementaryLemmas.PrismProduct
