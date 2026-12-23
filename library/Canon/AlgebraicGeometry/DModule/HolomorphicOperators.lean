import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheaf of differential operators of a complex manifold

A differential operator on an open `U` of a complex manifold `M` is a compatible family of
`ℂ`-linear endomorphisms of the holomorphic functions on the opens `V ≤ U` whose order is bounded
near every point of `U`. These form a sheaf of rings `𝒟_M`, and the sheaf `𝒪_M` of holomorphic
functions is a left `𝒟_M`-module.

## Main definitions

* `ComplementaryLemmas.Holomorphic.operatorSheaf`: the sheaf of rings `𝒟_M`.
* `ComplementaryLemmas.Holomorphic.functionModule`: the left `𝒟_M`-module `𝒪_M`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace DerivedGeometry
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

/-- The `ℂ`-algebra of holomorphic functions on an open subset `V` of a complex manifold `M`: the
functions which are smooth over `ℂ`. -/
abbrev Functions (V : Opens M) : Type := C^∞⟮I, V; 𝓘(ℂ), ℂ⟯

variable {M}

/-- Restriction of holomorphic functions. -/
def restrictFunctions {V W : Opens M} (h : W ≤ V) : Functions I M V →ₐ[ℂ] Functions I M W where
  __ := ContMDiffMap.restrictRingHom I 𝓘(ℂ) ℂ h
  commutes' _ := rfl

@[simp]
theorem restrictFunctions_apply {V W : Opens M} (h : W ≤ V) (f : Functions I M V) (x : W) :
    restrictFunctions I h f x = f ⟨x, h x.2⟩ :=
  rfl

/-- A family of `ℂ`-linear endomorphisms of the functions on the opens contained in `U`. -/
abbrev FunctionwiseEnd (U : Opens M) : Type :=
  ∀ V : {V : Opens M // V ≤ U}, Module.End ℂ (Functions I M V.1)

/-- The family commutes with restrictions, and every point of `U` has a neighbourhood on whose
opens its order is bounded. -/
def IsLocalOperator (U : Opens M) (P : FunctionwiseEnd I U) : Prop :=
  (∀ (V W : {V : Opens M // V ≤ U}) (h : W.1 ≤ V.1) (f : Functions I M V.1),
      restrictFunctions I h (P V f) = P W (restrictFunctions I h f)) ∧
    ∀ x ∈ U, ∃ W : Opens M, x ∈ W ∧ ∃ n : ℕ, ∀ V : {V : Opens M // V ≤ U}, V.1 ≤ W →
      IsDifferentialOperatorLE (Functions I M V.1) n (P V)

/-- The `ℂ`-algebra `𝒟_M(U)` of differential operators on an open `U` of a complex manifold `M`:
the `ℂ`-linear endomorphisms of the sheaf of holomorphic functions on `U` which have finite order
near every point. -/
def operatorsOn (U : Opens M) : Subalgebra ℂ (FunctionwiseEnd I U) where
  carrier := {P | IsLocalOperator I U P}
  mul_mem' := by
    rintro P Q ⟨hP, hP'⟩ ⟨hQ, hQ'⟩
    refine ⟨fun V W h s => ?_, fun x hx => ?_⟩
    · simp only [Pi.mul_apply, Module.End.mul_apply, hP V W h, hQ V W h]
    · obtain ⟨W, hW, m, hm⟩ := hP' x hx
      obtain ⟨W', hW', n, hn⟩ := hQ' x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, m + n, fun V hV =>
        (hm V (hV.trans inf_le_left)).comp (hn V (hV.trans inf_le_right))⟩
  one_mem' :=
    ⟨fun _ _ _ _ => rfl, fun _ _ => ⟨⊤, trivial, 0, fun _ _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro P Q ⟨hP, hP'⟩ ⟨hQ, hQ'⟩
    refine ⟨fun V W h s => ?_, fun x hx => ?_⟩
    · simp only [Pi.add_apply, LinearMap.add_apply, map_add, hP V W h, hQ V W h]
    · obtain ⟨W, hW, m, hm⟩ := hP' x hx
      obtain ⟨W', hW', n, hn⟩ := hQ' x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, max m n, fun V hV =>
        ((hm V (hV.trans inf_le_left)).mono (le_max_left m n)).add
          ((hn V (hV.trans inf_le_right)).mono (le_max_right m n))⟩
  zero_mem' :=
    ⟨fun _ _ _ _ => map_zero _,
      fun _ _ => ⟨⊤, trivial, 0, fun _ _ => IsDifferentialOperatorLE.zero 0⟩⟩
  algebraMap_mem' c :=
    ⟨fun V W h s => by simp [Pi.algebraMap_apply],
      fun _ _ => ⟨⊤, trivial, 0, fun _ _ a m => by simp [Pi.algebraMap_apply]⟩⟩

/-- Restriction of differential operators to a smaller open. -/
def restrictOperators {U U' : Opens M} (h : U' ≤ U) : operatorsOn I U →ₐ[ℂ] operatorsOn I U' :=
  AlgHom.codRestrict
    ((AlgHom.pi fun V : {V : Opens M // V ≤ U'} =>
      Pi.evalAlgHom ℂ (fun V : {V : Opens M // V ≤ U} => Module.End ℂ (Functions I M V.1))
        ⟨V.1, V.2.trans h⟩).comp (operatorsOn I U).val)
    _ fun P => ⟨fun V W hVW s => P.2.1 ⟨V.1, V.2.trans h⟩ ⟨W.1, W.2.trans h⟩ hVW s,
      fun x hx => by
        obtain ⟨W, hW, n, hn⟩ := P.2.2 x (h hx)
        exact ⟨W, hW, n, fun V hV => hn ⟨V.1, V.2.trans h⟩ hV⟩⟩

variable (M)

/-- The presheaf of rings `U ↦ 𝒟_M(U)`. -/
def operatorPresheaf : TopCat.Presheaf RingCat.{0} (TopCat.of M) where
  obj U := RingCat.of (operatorsOn I U.unop)
  map i := RingCat.ofHom (restrictOperators I i.unop.le).toRingHom

theorem operatorPresheaf_isSheaf : (operatorPresheaf I M).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  -- holomorphic functions are determined locally and glue
  have hO := fun (V : Opens M) (T : ι → Opens M) (hT : ∀ i, T i ≤ V)
      (hcover : V ≤ iSup T) (b : ∀ i, Functions I M (T i))
      (hb : ∀ i j, restrictFunctions I (inf_le_left : T i ⊓ T j ≤ T i) (b i) =
        restrictFunctions I (inf_le_right : T i ⊓ T j ≤ T j) (b j)) =>
    (smoothSheaf I 𝓘(ℂ) M ℂ).existsUnique_gluing' T V (fun i => homOfLE (hT i)) hcover b
      (fun i j => hb i j)
  have hcomp : ∀ i j (W : Opens M) (hi : W ≤ U i) (hj : W ≤ U j),
      (sf i).1 ⟨W, hi⟩ = (sf j).1 ⟨W, hj⟩ := fun i j W hi hj =>
    congrArg (fun P : operatorsOn I (U i ⊓ U j) => P.1 ⟨W, le_inf hi hj⟩) (hsf i j)
  have hcov : ∀ V : {V : Opens M // V ≤ iSup U}, V.1 ≤ iSup fun i => V.1 ⊓ U i := by
    intro V
    rw [← inf_iSup_eq]
    exact le_inf le_rfl V.2
  have hglue : ∀ (V : {V : Opens M // V ≤ iSup U}) (s : Functions I M V.1),
      ∃! t : Functions I M V.1, ∀ i, restrictFunctions I inf_le_left t =
        (sf i).1 ⟨V.1 ⊓ U i, inf_le_right⟩ (restrictFunctions I inf_le_left s) := by
    intro V s
    refine hO V.1 (fun i => V.1 ⊓ U i) (fun i => inf_le_left) (hcov V) _ fun i j => ?_
    have hi : V.1 ⊓ U i ⊓ (V.1 ⊓ U j) ≤ U i := inf_le_left.trans inf_le_right
    have hj : V.1 ⊓ U i ⊓ (V.1 ⊓ U j) ≤ U j := inf_le_right.trans inf_le_right
    rw [(sf i).2.1 ⟨_, inf_le_right⟩ ⟨_, hi⟩ inf_le_left,
      (sf j).2.1 ⟨_, inf_le_right⟩ ⟨_, hj⟩ inf_le_right, hcomp i j _ hi hj]
    rfl
  choose g hg hguniq using hglue
  let P : FunctionwiseEnd I (iSup U) := fun V =>
    { toFun := g V
      map_add' := fun s t => (hguniq V (s + t) _ fun i => by
        simp only [map_add, hg V s i, hg V t i]).symm
      map_smul' := fun c s => (hguniq V (c • s) _ fun i => by
        simp only [map_smul, hg V s i, RingHom.id_apply]).symm }
  have hP : ∀ i (V : {V : Opens M // V ≤ iSup U}) (hV : V.1 ≤ U i),
      P V = (sf i).1 ⟨V.1, hV⟩ := by
    intro i V hV
    refine LinearMap.ext fun s => (hguniq V s _ fun j => ?_).symm
    rw [(sf i).2.1 ⟨V.1, hV⟩ ⟨V.1 ⊓ U j, inf_le_left.trans hV⟩ inf_le_left,
      hcomp i j _ (inf_le_left.trans hV) inf_le_right]
  have hmem : IsLocalOperator I (iSup U) P := by
    refine ⟨fun V W h s => ?_, fun x hx => ?_⟩
    · refine hguniq W _ _ fun i => ?_
      have hV := congrArg (restrictFunctions I (inf_le_inf_right (U i) h)) (hg V s i)
      rw [(sf i).2.1 ⟨_, inf_le_right⟩ ⟨_, inf_le_right⟩ (inf_le_inf_right (U i) h)] at hV
      exact hV
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      obtain ⟨W, hW, n, hn⟩ := (sf i).2.2 x hi
      refine ⟨W ⊓ U i, ⟨hW, hi⟩, n, fun V hV => ?_⟩
      rw [hP i V (hV.trans inf_le_right)]
      exact hn ⟨V.1, hV.trans inf_le_right⟩ (hV.trans inf_le_left)
  refine ⟨⟨P, hmem⟩, fun i => Subtype.ext (funext fun V => ?_), fun Q hQ => ?_⟩
  · exact hP i ⟨V.1, V.2.trans (le_iSup U i)⟩ V.2
  · refine Subtype.ext (funext fun V => LinearMap.ext fun s => hguniq V s _ fun i => ?_)
    rw [Q.2.1 V ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩ inf_le_left]
    exact congrArg (fun R : operatorsOn I (U i) =>
      R.1 ⟨V.1 ⊓ U i, inf_le_right⟩ (restrictFunctions I inf_le_left s)) (hQ i)

/-- The sheaf of rings `𝒟_M` of differential operators with holomorphic coefficients on a complex
manifold `M`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, 5.1
Convention: the operators are the endomorphisms of finite order of the sheaf of holomorphic functions, in Grothendieck's sense; in coordinates they are the finite sums of functions times partial derivatives. -/
def operatorSheaf : Sheaf (Opens.grothendieckTopology (TopCat.of M)) RingCat.{0} :=
  ⟨operatorPresheaf I M, operatorPresheaf_isSheaf I M⟩

/-- The action of a differential operator on `U` on the functions on `U`. -/
@[implicit_reducible]
def operatorAction (U : Opens M) : Module ((operatorSheaf I M).obj.obj (op U)) (Functions I M U) :=
  Module.compHom (Functions I M U)
    ((Pi.evalRingHom (fun V : {V : Opens M // V ≤ U} => Module.End ℂ (Functions I M V.1))
      ⟨U, le_rfl⟩).comp (operatorsOn I U).val.toRingHom)

/-- The holomorphic functions as a presheaf of left modules over the differential operators. -/
def functionPresheafModule : PresheafOfModules.{0} (operatorSheaf I M).obj where
  obj U :=
    letI := operatorAction I M U.unop
    ModuleCat.of ((operatorSheaf I M).obj.obj U) (Functions I M U.unop)
  map {U V} i :=
    letI := operatorAction I M U.unop
    letI := operatorAction I M V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((operatorSheaf I M).obj.map i).hom).obj
        (ModuleCat.of ((operatorSheaf I M).obj.obj V) (Functions I M V.unop)))
      { toFun := restrictFunctions I i.unop.le
        map_add' := map_add _
        map_smul' := fun P s => P.2.1 ⟨U.unop, le_rfl⟩ ⟨V.unop, i.unop.le⟩ i.unop.le s }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf `𝒪_M` of holomorphic functions as a left `𝒟_M`-module, operators acting on functions
in the usual way. -/
def functionModule : SheafOfModules.{0} (operatorSheaf I M) where
  val := functionPresheafModule I M
  isSheaf := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).2
    (smoothSheaf I 𝓘(ℂ) M ℂ).property

end ComplementaryLemmas.Holomorphic

end
