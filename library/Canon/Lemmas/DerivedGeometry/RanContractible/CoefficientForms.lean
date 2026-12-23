import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.DGModule.Recursion
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientCycles

/-!
# Forms killed by every face, with coefficients in a complex

Over a `ℚ`-algebra there are closed forms of top degree on the simplices, killed by every face,
each the differential of a form whose zeroth face is the previous one and whose other faces vanish.
Multiplication by them identifies the homology of a complex with coefficients in a dg algebra `R`
with that of the combinations with coefficients in `R ⊗ Ω(Δⁿ)` killed by every face, with a shift
by `n`.

## Main definitions and results

* `DerivedGeometry.RanContractible.fundamentalForm`, `capForm`: the forms.
* `DerivedGeometry.RanContractible.exists_class`: every cycle killed by every face is homologous to
  a product with the form.
* `DerivedGeometry.RanContractible.exists_boundary_of_fundamental`: only boundaries give
  boundaries.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k]

/-- The algebra `R ⊗ Ω(Δⁿ)`. -/
abbrev formsLevel (R : CommDGAlgCat.{u} k) (n : ℕ) : CommDGAlgCat.{u} k :=
  (tensorForms R).obj (op ⦋n⦌)

/-- Restriction to a face. -/
abbrev faceHom (R : CommDGAlgCat.{u} k) {n : ℕ} (j : Fin (n + 2)) :
    formsLevel R (n + 1) ⟶ formsLevel R n :=
  (tensorForms R).map (SimplexCategory.δ j).op

/-- Forms killed by every face; on a point, all. -/
def IsFaceless (R : CommDGAlgCat.{u} k) {n : ℕ} (x : (formsLevel R n).obj.carrier) : Prop :=
  match n, x with
  | 0, _ => True
  | _ + 1, x => ∀ j, (faceHom R j).hom.toAlgHom x = 0

/-- A form killed by every face is the zeroth face of one whose other faces vanish. -/
theorem exists_cap (R : CommDGAlgCat.{u} k) {n : ℕ} {l : ℤ} {x : (formsLevel R n).obj.carrier}
    (hxl : x ∈ (formsLevel R n).obj.deg l) (hx : IsFaceless R x) :
    ∃ y ∈ (formsLevel R (n + 1)).obj.deg l, (faceHom R 0).hom.toAlgHom y = x ∧
      ∀ j, j ≠ 0 → (faceHom R j).hom.toAlgHom y = 0 := by
  let v : Fin (n + 2) → formsPart R l _⦋n⦌ := Function.update 0 0 ⟨x, hxl⟩
  have hv : IsSphere v := by
    cases n with
    | zero => trivial
    | succ n =>
      have h : ∀ q p, (formsPart R l).δ p (v q) = 0 := fun q p => by
        rcases eq_or_ne q 0 with rfl | hq
        · rw [show v 0 = ⟨x, hxl⟩ from Function.update_self ..]
          exact Subtype.ext (hx p)
        · rw [show v q = 0 from Function.update_of_ne hq ..]
          exact map_zero _
      exact fun a b _ => (h _ _).trans (h _ _).symm
  obtain ⟨y, hy⟩ := DGModule.exists_formsPart_faces_eq hv
  refine ⟨y.1, y.2, ?_, fun j hj => ?_⟩
  · exact congrArg Subtype.val ((hy 0).trans (Function.update_self ..))
  · exact congrArg Subtype.val ((hy j).trans (Function.update_of_ne hj ..))

variable (k) in
/-- Closed forms of top degree on the simplices, killed by every face, over the ground ring. -/
def fundamentalData (n : ℕ) : {w : (formsLevel (groundAlgebra k) n).obj.carrier //
    w ∈ (formsLevel (groundAlgebra k) n).obj.deg (-(n : ℤ)) ∧
      (formsLevel (groundAlgebra k) n).obj.d w = 0 ∧ IsFaceless (groundAlgebra k) w} :=
  match n with
  | 0 => ⟨1, by simpa using SetLike.one_mem_graded (formsLevel (groundAlgebra k) 0).obj.deg,
      DGAlgCat.d_unit _, trivial⟩
  | n + 1 =>
    let w := fundamentalData n
    let h := exists_cap (groundAlgebra k) w.2.1 w.2.2.2
    ⟨(formsLevel (groundAlgebra k) (n + 1)).obj.d h.choose, by
      convert (formsLevel (groundAlgebra k) (n + 1)).obj.d_mem h.choose_spec.1 using 2
      push_cast
      ring,
      DGAlgCat.d_d _ _, fun j => by
      rw [DGAlgCat.Hom.map_d]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [h.choose_spec.2.1, w.2.2.1]
      · rw [h.choose_spec.2.2 j hj, map_zero]⟩

variable (R : CommDGAlgCat.{u} k) (n : ℕ)

/-- The closed form of top degree, in `R ⊗ Ω(Δⁿ)`. -/
def fundamentalForm : (formsLevel R n).obj.carrier :=
  ((tensorFormsHom (fromGround R)).app (op ⦋n⦌)).hom.toAlgHom (fundamentalData k n).1

/-- The form with zeroth face the fundamental one and the other faces zero. -/
def capForm : (formsLevel R (n + 1)).obj.carrier :=
  ((tensorFormsHom (fromGround R)).app (op ⦋n + 1⦌)).hom.toAlgHom
    (exists_cap (groundAlgebra k) (fundamentalData k n).2.1 (fundamentalData k n).2.2.2).choose

theorem fundamentalForm_zero : fundamentalForm R 0 = 1 :=
  map_one _

theorem fundamentalForm_mem :
    fundamentalForm R n ∈ (formsLevel R n).obj.deg (-(n : ℤ)) :=
  ((tensorFormsHom (fromGround R)).app (op ⦋n⦌)).hom.map_mem (fundamentalData k n).2.1

theorem d_fundamentalForm : (formsLevel R n).obj.d (fundamentalForm R n) = 0 := by
  rw [fundamentalForm, ← DGAlgCat.Hom.map_d, (fundamentalData k n).2.2.1, map_zero]

theorem capForm_mem : capForm R n ∈ (formsLevel R (n + 1)).obj.deg (-(n : ℤ)) :=
  ((tensorFormsHom (fromGround R)).app (op ⦋n + 1⦌)).hom.map_mem
    (exists_cap (groundAlgebra k) (fundamentalData k n).2.1
      (fundamentalData k n).2.2.2).choose_spec.1

theorem d_capForm :
    (formsLevel R (n + 1)).obj.d (capForm R n) = fundamentalForm R (n + 1) :=
  (((tensorFormsHom (fromGround R)).app (op ⦋n + 1⦌)).hom.map_d _).symm

theorem fundamentalForm_face (j : Fin (n + 2)) :
    (faceHom R j).hom.toAlgHom (fundamentalForm R (n + 1)) = 0 :=
  (congrArg (fun g : formsLevel (groundAlgebra k) (n + 1) ⟶ formsLevel R n =>
      g.hom.toAlgHom (fundamentalData k (n + 1)).1)
    ((tensorFormsHom (fromGround R)).naturality (SimplexCategory.δ j).op)).symm.trans
    ((congrArg _ ((fundamentalData k (n + 1)).2.2.2 j)).trans (map_zero _))

theorem capForm_face (j : Fin (n + 2)) :
    (faceHom R j).hom.toAlgHom (capForm R n) = if j = 0 then fundamentalForm R n else 0 := by
  refine (congrArg (fun g : formsLevel (groundAlgebra k) (n + 1) ⟶ formsLevel R n =>
      g.hom.toAlgHom (exists_cap (groundAlgebra k) (fundamentalData k n).2.1
        (fundamentalData k n).2.2.2).choose)
    ((tensorFormsHom (fromGround R)).naturality (SimplexCategory.δ j).op)).symm.trans ?_
  split_ifs with h
  · subst h
    exact congrArg _ (exists_cap (groundAlgebra k) (fundamentalData k n).2.1
      (fundamentalData k n).2.2.2).choose_spec.2.1
  · exact (congrArg _ ((exists_cap (groundAlgebra k) (fundamentalData k n).2.1
      (fundamentalData k n).2.2.2).choose_spec.2.2 j h)).trans (map_zero _)

/-- The fundamental forms are natural. -/
theorem map_fundamentalForm {R' : CommDGAlgCat.{u} k} (f : R ⟶ R') :
    ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (fundamentalForm R n) =
      fundamentalForm R' n :=
  congrArg (fun φ : tensorForms (groundAlgebra k) ⟶ tensorForms R' =>
      (φ.app (op ⦋n⦌)).hom.toAlgHom (fundamentalData k n).1)
    ((tensorFormsHom_comp _ _).symm.trans
      (congrArg tensorFormsHom (groundAlgebra_hom_ext (fromGround R ≫ f) (fromGround R'))))

/-- The capping forms are natural. -/
theorem map_capForm {R' : CommDGAlgCat.{u} k} (f : R ⟶ R') :
    ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom (capForm R n) = capForm R' n :=
  congrArg (fun φ : tensorForms (groundAlgebra k) ⟶ tensorForms R' =>
      (φ.app (op ⦋n + 1⦌)).hom.toAlgHom (exists_cap (groundAlgebra k) (fundamentalData k n).2.1
        (fundamentalData k n).2.2.2).choose)
    ((tensorFormsHom_comp _ _).symm.trans
      (congrArg tensorFormsHom (groundAlgebra_hom_ext (fromGround R ≫ f) (fromGround R'))))

variable (W : SemifreeModule (groundAlgebra k).obj) {n}

/-- A combination with coefficients in `R`, as constants. -/
abbrev constantChain (n : ℕ) : Chain W R →ₗ[k] Chain W (formsLevel R n) :=
  chainMap W (constants R (op ⦋n⦌))

/-- Restriction of combinations to a face. -/
abbrev faceChain (j : Fin (n + 2)) :
    Chain W (formsLevel R (n + 1)) →ₗ[k] Chain W (formsLevel R n) :=
  chainMap W (faceHom R j)

/-- Combinations whose coefficients are killed by every face. -/
def IsFacelessChain (x : Chain W (formsLevel R n)) : Prop :=
  ∀ i, IsFaceless R (x i)

variable {R W}

theorem isFacelessChain_iff {x : Chain W (formsLevel R (n + 1))} :
    IsFacelessChain R W x ↔ ∀ j, faceChain R W j x = 0 :=
  ⟨fun h j => Finsupp.ext fun i => h i j, fun h i j => DFunLike.congr_fun (h j) i⟩

theorem faceChain_constantChain (j : Fin (n + 2)) (z : Chain W R) :
    faceChain R W j (constantChain R W (n + 1) z) = constantChain R W n z :=
  (chainMap_comp W _ _ z).symm.trans
    (congrArg (fun g => chainMap W g z) (constants_map (R := R) (SimplexCategory.δ j).op))

theorem chainD_fundamental_smul {z : Chain W R} (hz : chainD W R z = 0) :
    chainD W (formsLevel R n) (fundamentalForm R n • constantChain R W n z) = 0 := by
  rw [chainD_smul, d_fundamentalForm, ← chainMap_chainD, hz, map_zero, smul_zero, add_zero]
  exact zero_smul (formsLevel R n).obj.carrier _

theorem chainD_capForm_smul {z : Chain W R} (hz : chainD W R z = 0) :
    chainD W (formsLevel R (n + 1)) (capForm R n • constantChain R W (n + 1) z) =
      fundamentalForm R (n + 1) • constantChain R W (n + 1) z := by
  rw [chainD_smul, d_capForm, ← chainMap_chainD, hz, map_zero, smul_zero, add_zero]

theorem faceChain_capForm_smul (j : Fin (n + 2)) (z : Chain W R) :
    faceChain R W j (capForm R n • constantChain R W (n + 1) z) =
      (if j = 0 then fundamentalForm R n else 0) • constantChain R W n z := by
  rw [chainMap_smul, capForm_face, faceChain_constantChain]

/-- A combination killed by every face is the zeroth face of one whose other faces vanish. -/
theorem exists_capChain {l : ℤ} {x : Chain W (formsLevel R n)}
    (hxl : x ∈ chainDeg W (formsLevel R n) l) (hx : IsFacelessChain R W x) :
    ∃ y ∈ chainDeg W (formsLevel R (n + 1)) l, faceChain R W 0 y = x ∧
      ∀ j, j ≠ 0 → faceChain R W j y = 0 := by
  classical
  choose b hbl hb₀ hb using fun i => exists_cap R (hxl i) (hx i)
  let y : Chain W (formsLevel R (n + 1)) := ∑ i ∈ x.support, Finsupp.single i (b i)
  have hy : ∀ i, y i = if i ∈ x.support then b i else 0 := fun i => by
    simp only [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' x.support i]
  refine ⟨y, fun i => ?_, Finsupp.ext fun i => ?_, fun j hj => Finsupp.ext fun i => ?_⟩
  · rw [hy]
    split_ifs
    exacts [hbl i, zero_mem _]
  · rw [chainMap_apply, hy]
    split_ifs with h
    · exact hb₀ i
    · rw [map_zero, Finsupp.notMem_support_iff.1 h]
  · rw [chainMap_apply, hy, Finsupp.zero_apply]
    split_ifs
    · exact hb i j hj
    · exact map_zero _

/-- The zeroth face of a combination whose other faces vanish is killed by every face. -/
theorem isFacelessChain_face_zero {y : Chain W (formsLevel R (n + 1))}
    (hy : ∀ j, j ≠ 0 → faceChain R W j y = 0) : IsFacelessChain R W (faceChain R W 0 y) := by
  cases n with
  | zero => exact fun i => trivial
  | succ n =>
    rw [isFacelessChain_iff]
    intro i
    have e₀ : (SimplexCategory.δ (0 : Fin (n + 3))).op ≫ (SimplexCategory.δ i).op =
        (SimplexCategory.δ i.succ).op ≫ (SimplexCategory.δ (0 : Fin (n + 2))).op :=
      congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (Fin.zero_le i)).symm
    have e : faceHom R (n := n + 1) 0 ≫ faceHom R i = faceHom R i.succ ≫ faceHom R 0 :=
      ((tensorForms R).map_comp _ _).symm.trans
        ((congrArg (tensorForms R).map e₀).trans ((tensorForms R).map_comp _ _))
    refine (chainMap_comp W _ _ y).symm.trans ((congrArg (fun g => chainMap W g y) e).trans ?_)
    refine (chainMap_comp W _ _ y).trans ?_
    show chainMap W (faceHom R 0) (faceChain R W i.succ y) = 0
    rw [hy _ (Fin.succ_ne_zero i), map_zero]

theorem isFacelessChain_fundamental (z : Chain W R) :
    IsFacelessChain R W (fundamentalForm R n • constantChain R W n z) := by
  cases n with
  | zero => exact fun i => trivial
  | succ n =>
    rw [isFacelessChain_iff]
    intro j
    rw [chainMap_smul, fundamentalForm_face]
    exact zero_smul (formsLevel R n).obj.carrier _

/-- On a point combinations of constants are all. -/
theorem constantChain_zero_bijective : Function.Bijective (constantChain R W 0) := by
  refine ⟨Finsupp.mapRange_injective _ (map_zero _)
    (DGModule.constIncl_zero_bijective (R := R)).1, ?_⟩
  exact Finsupp.mapRange_surjective _ (map_zero _) (DGModule.constIncl_zero_bijective (R := R)).2

theorem constantChain_zero_mem_iff {m : ℤ} {z : Chain W R} :
    constantChain R W 0 z ∈ chainDeg W (formsLevel R 0) m ↔ z ∈ chainDeg W R m := by
  refine ⟨fun h i => ?_, fun h => chainMap_mem W _ h⟩
  have e : (constants R (op ⦋0⦌)).hom.toAlgHom
      (DirectSum.decompose R.obj.deg (z i) (m - W.degree i) : R.obj.carrier) =
      (constants R (op ⦋0⦌)).hom.toAlgHom (z i) :=
    (CommDGAlgCat.map_decompose (constants R (op ⦋0⦌)) _ _).trans
      (DirectSum.decompose_of_mem_same _ (h i))
  rw [← (DGModule.constIncl_zero_bijective (R := R)).1 e]
  exact Submodule.coe_mem _

variable [Algebra ℚ k]

/-- Combinations whose faces other than the zeroth vanish form an acyclic complex. -/
theorem exists_horn_chain_primitive {l : ℤ} {x : Chain W (formsLevel R (n + 1))}
    (hxl : x ∈ chainDeg W (formsLevel R (n + 1)) l) (hx : ∀ j, j ≠ 0 → faceChain R W j x = 0)
    (hdx : chainD W (formsLevel R (n + 1)) x = 0) :
    ∃ y ∈ chainDeg W (formsLevel R (n + 1)) (l + 1), (∀ j, j ≠ 0 → faceChain R W j y = 0) ∧
      chainD W (formsLevel R (n + 1)) y = x := by
  obtain ⟨y, hy, hy₀, hdy⟩ := (coefficients W (formsLevel R (n + 1))).exists_kernel_primitive
    (fun q : {q : Fin (n + 2) // q ≠ 0} => (faceHom R q.1).hom)
    (fun m a ha ha₀ hda => by
      obtain ⟨c, hc, hc₀, hdc⟩ := exists_horn_primitive R 0 ha (fun q hq => ha₀ ⟨q, hq⟩) hda
      exact ⟨c, hc, fun q => hc₀ q.1 q.2, hdc⟩)
    (n := l + 1) (x := x) (by rw [add_sub_cancel_right]; exact hxl)
    (fun i q => DFunLike.congr_fun (hx q.1 q.2) i) hdx
  exact ⟨y, hy, fun j hj => Finsupp.ext fun i => hy₀ i ⟨j, hj⟩, hdy⟩

/-- **Every cycle killed by every face is homologous to a product with the fundamental form.** -/
theorem exists_class {n : ℕ} {l : ℤ} {x : Chain W (formsLevel R n)}
    (hx : x ∈ chainCycles W (formsLevel R n) l) (hxf : IsFacelessChain R W x) :
    ∃ z ∈ chainCycles W R (l + n), ∃ h ∈ chainDeg W (formsLevel R n) (l + 1),
      IsFacelessChain R W h ∧
        x = fundamentalForm R n • constantChain R W n z + chainD W (formsLevel R n) h := by
  induction n generalizing l with
  | zero =>
    obtain ⟨z, rfl⟩ := constantChain_zero_bijective.2 x
    refine ⟨z, ⟨by simpa using constantChain_zero_mem_iff.1 hx.1, ?_⟩, 0, zero_mem _,
      fun i => trivial, ?_⟩
    · apply constantChain_zero_bijective.1
      rw [map_zero]
      exact (chainMap_chainD W _ z).trans hx.2
    · rw [map_zero, add_zero, fundamentalForm_zero]
      exact (one_smul (formsLevel R 0).obj.carrier _).symm
  | succ n ih =>
    obtain ⟨y, hy, hyf, hdy⟩ := exists_horn_chain_primitive hx.1
      (fun j _ => isFacelessChain_iff.1 hxf j) hx.2
    have hy₀ : faceChain R W 0 y ∈ chainCycles W (formsLevel R n) (l + 1) :=
      ⟨chainMap_mem W _ hy, show chainD W _ _ = 0 by
        rw [← chainMap_chainD, hdy, isFacelessChain_iff.1 hxf 0]⟩
    obtain ⟨z, hz, h, hh, hhf, e⟩ := ih hy₀ (isFacelessChain_face_zero hyf)
    obtain ⟨H, hH, hH₀, hHf⟩ := exists_capChain hh hhf
    have hz' : z ∈ chainCycles W R (l + (n + 1 : ℕ)) := by
      convert hz using 2
      push_cast
      ring
    refine ⟨z, hz', y - capForm R n • constantChain R W (n + 1) z -
      chainD W (formsLevel R (n + 1)) H,
      sub_mem (sub_mem hy ?_) ?_, isFacelessChain_iff.2 fun j => ?_, ?_⟩
    · convert smul_mem_chainDeg W (capForm_mem R n) (chainMap_mem W _ hz.1) using 2
      ring
    · simpa using chainD_mem W hH
    · rw [map_sub, map_sub, faceChain_capForm_smul, chainMap_chainD]
      split_ifs with hj
      · subst hj
        rw [hH₀, e]
        abel
      · rw [hyf j hj, hHf j hj, map_zero]
        simp
    · rw [map_sub, map_sub, chainD_chainD, chainD_capForm_smul hz.2, hdy]
      abel

/-- **Only boundaries give boundaries.** -/
theorem exists_boundary_of_fundamental {n : ℕ} {m : ℤ} {z : Chain W R}
    (hz : z ∈ chainCycles W R m) {h : Chain W (formsLevel R n)}
    (hh : h ∈ chainDeg W (formsLevel R n) (m - n + 1)) (hhf : IsFacelessChain R W h)
    (e : chainD W (formsLevel R n) h = fundamentalForm R n • constantChain R W n z) :
    ∃ w ∈ chainDeg W R (m + 1), chainD W R w = z := by
  induction n with
  | zero =>
    obtain ⟨w, rfl⟩ := constantChain_zero_bijective.2 h
    refine ⟨w, by simpa using constantChain_zero_mem_iff.1 hh,
      constantChain_zero_bijective.1 ?_⟩
    refine (chainMap_chainD W _ w).trans (e.trans ?_)
    rw [fundamentalForm_zero]
    exact one_smul (formsLevel R 0).obj.carrier _
  | succ n ih =>
    obtain ⟨H, hH, hHf, hdH⟩ := exists_horn_chain_primitive
      (l := m - n) (x := capForm R n • constantChain R W (n + 1) z - h)
      (sub_mem (by
        convert smul_mem_chainDeg W (capForm_mem R n) (chainMap_mem W _ hz.1) using 2
        ring) (by
        convert hh using 2
        push_cast
        ring))
      (fun j hj => by
        rw [map_sub, faceChain_capForm_smul, if_neg hj, isFacelessChain_iff.1 hhf j]
        simp)
      (by rw [map_sub, chainD_capForm_smul hz.2, e, sub_self])
    refine ih (h := faceChain R W 0 H) (chainMap_mem W _ hH)
      (isFacelessChain_face_zero hHf) ?_
    rw [← chainMap_chainD, hdH, map_sub, faceChain_capForm_smul, if_pos rfl,
      isFacelessChain_iff.1 hhf 0, sub_zero]

end DerivedGeometry.RanContractible

end
