import Canon.AlgebraicTopology.SimplicialSet.Smooth.Widening.Agreement

open CategoryTheory Limits Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- The multi-indices `α : [m] → I` that the print keeps, read in a bare category: those for
which some object `X` carries maps `g k : X ⟶ U (α k)` whose composites `g k ≫ f (α k)` all
agree. -/
def CechLiveIndex (f : ∀ i, U i ⟶ V) (m : ℕ) : Type v :=
  {α : Fin (m + 1) → I //
    ∃ (X : C) (g : ∀ k, X ⟶ U (α k)), ∀ k l, g k ≫ f (α k) = g l ≫ f (α l)}

/-- For a set `P` of multi-indices `α : [m] → I`, the map from the coproduct of the summands
`Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})` over `P` into the coproduct over all multi-indices:
on the summand `α`, the coprojection of index `α`. -/
def cechRestrictInclusion (f : ∀ i, U i ⟶ V) (m : ℕ) (P : (Fin (m + 1) → I) → Prop) :
    ∐ (fun α : {α : Fin (m + 1) → I // P α} => cechSummand f α.1) ⟶ ∐ cechSummands f ⦋m⦌ :=
  Sigma.desc fun α => Sigma.ι (cechSummands f ⦋m⦌) α.1

/-- On points, `cechRestrictInclusion` sends the point `y` of the summand `α` to the point `y`
of the summand `α`. -/
theorem cechRestrictInclusion_ι_app (f : ∀ i, U i ⟶ V) (m : ℕ) (P : (Fin (m + 1) → I) → Prop)
    (α : {α : Fin (m + 1) → I // P α}) (W : Cᵒᵖ) (y : (cechSummand f α.1).obj W) :
    (cechRestrictInclusion f m P).app W
        ((Sigma.ι (fun α : {α : Fin (m + 1) → I // P α} => cechSummand f α.1) α).app W y) =
      (Sigma.ι (cechSummands f ⦋m⦌) α.1).app W y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_desc
    (fun α : {α : Fin (m + 1) → I // P α} => Sigma.ι (cechSummands f ⦋m⦌) α.1) α) W) y

/-- If a set `P` of multi-indices contains every multi-index to which some object maps
compatibly, the coproduct of the summands over `P` is the coproduct over all multi-indices: the
summands left out are empty at every object. -/
theorem isIso_cechRestrictInclusion (f : ∀ i, U i ⟶ V) (m : ℕ) (P : (Fin (m + 1) → I) → Prop)
    (hP : ∀ α, (∃ (X : C) (g : ∀ k, X ⟶ U (α k)),
      ∀ k l, g k ≫ f (α k) = g l ≫ f (α l)) → P α) :
    IsIso (cechRestrictInclusion f m P) := by
  suffices h : ∀ W, IsIso ((cechRestrictInclusion f m P).app W) from NatIso.isIso_of_isIso_app _
  intro W
  obtain ⟨X⟩ := W
  rw [isIso_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨β, x, rfl⟩ := sigma_ι_app_surjective _ _ x
    obtain ⟨γ, y, rfl⟩ := sigma_ι_app_surjective _ _ y
    rw [cechRestrictInclusion_ι_app, cechRestrictInclusion_ι_app] at hxy
    have h := sigma_ι_app_eq (cechSummands f ⦋m⦌) (op X) hxy
    obtain rfl : β = γ := Subtype.ext (congrArg Sigma.fst h)
    obtain rfl : x = y := eq_of_heq (Sigma.mk.inj h).2
    rfl
  · intro z
    obtain ⟨α, y, rfl⟩ := sigma_ι_app_surjective _ _ z
    have hα : P α := hP α ⟨X,
      fun k => (WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X) y,
      fun k l => (cechSummand_π_comp f α y k).trans (cechSummand_π_comp f α y l).symm⟩
    exact ⟨_, cechRestrictInclusion_ι_app f m P ⟨α, hα⟩ (op X) y⟩

/-- The isomorphism `∐_{α ∈ P} ≅ ∐_α` of summands, for a set `P` of multi-indices that contains
every multi-index to which some object maps compatibly. -/
def cechRestrictIso (f : ∀ i, U i ⟶ V) (m : ℕ) (P : (Fin (m + 1) → I) → Prop)
    (hP : ∀ α, (∃ (X : C) (g : ∀ k, X ⟶ U (α k)),
      ∀ k l, g k ≫ f (α k) = g l ≫ f (α l)) → P α) :
    ∐ (fun α : {α : Fin (m + 1) → I // P α} => cechSummand f α.1) ≅ ∐ cechSummands f ⦋m⦌ :=
  haveI := isIso_cechRestrictInclusion f m P hP
  asIso (cechRestrictInclusion f m P)

/-- Degree `m` of `Presheaf.cechNerve f` is the coproduct, over the multi-indices `α : [m] → I`
to which some object maps compatibly (`CechLiveIndex`), of the summands
`Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`: the index restriction of the print, read in a bare
category, changes degree `m` only up to isomorphism. Any family `f` is allowed. -/
def cechNerveDegreeIsoLive (f : ∀ i, U i ⟶ V) (m : ℕ) :
    cechNerve f ⋙ (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋m⦌) ≅
      ∐ fun α : CechLiveIndex f m => cechSummand f α.1 :=
  (asIso (cechNerveComparison f ⦋m⦌)).symm ≪≫ (cechRestrictIso f m _ fun _ h => h).symm

/-- On a category with an empty object the bare-category reading keeps more than the print: in
the subsets of `Bool`, over `Set.univ`, the empty set maps to both `{false}` and `{true}`, so
the multi-index `(false, true)` is kept although `{false} ∩ {true} = ∅`. -/
theorem exists_cechLiveIndex_iInter_eq_empty :
    ∃ α : CechLiveIndex (fun b : Bool => homOfLE (Set.subset_univ ({b} : Set Bool))) 1,
      (⋂ k, ({α.1 k} : Set Bool)) = ∅ := by
  refine ⟨⟨![false, true], ∅, fun _ => homOfLE (Set.empty_subset _),
    fun _ _ => Subsingleton.elim _ _⟩, Set.subset_empty_iff.1 fun x hx => ?_⟩
  have h0 : x = false := by simpa using Set.mem_iInter.1 hx 0
  have h1 : x = true := by simpa using Set.mem_iInter.1 hx 1
  exact Bool.false_ne_true (h0.symm.trans h1)

end CategoryTheory.Presheaf

namespace CartesianSpace

/-- Every cartesian space is inhabited: `Cart` has no empty object. -/
theorem nonempty_carrier (X : CartesianSpace) : Nonempty X.carrier :=
  X.diffeomorphic.elim fun e => ⟨e.symm 0⟩

/-- In `Cart`, for any family `f i : U i ⟶ V` and multi-index `α : [m] → I`, some cartesian
space maps compatibly to all the `U (α k)` exactly when the images of the `f (α k)` meet:
`U_{α 0} ∩ ⋯ ∩ U_{α m} ≠ ∅`. -/
theorem exists_cechCone_iff_nonempty_iInter {I : Type} {U : I → CartesianSpace}
    {V : CartesianSpace} (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) :
    (∃ (X : CartesianSpace) (g : ∀ k, X ⟶ U (α k)), ∀ k l, g k ≫ f (α k) = g l ≫ f (α l)) ↔
      (⋂ k, Set.range (f (α k))).Nonempty := by
  constructor
  · rintro ⟨X, g, h⟩
    obtain ⟨x⟩ := X.nonempty_carrier
    refine ⟨f (α 0) (g 0 x), Set.mem_iInter.2 fun k => ⟨g k x, ?_⟩⟩
    exact congrArg (fun φ : X ⟶ V => φ x) (h k 0)
  · rintro ⟨p, hp⟩
    choose u hu using Set.mem_iInter.1 hp
    refine ⟨ExtendedSimplex.cartesianSpace 0, fun k => ContMDiffMap.const (u k),
      fun k l => ContMDiffMap.ext fun x => ?_⟩
    exact (hu k).trans (hu l).symm

/-- In `Cart`, degree `m` of `Presheaf.cechNerve f` is the coproduct, over the multi-indices
`α : [m] → I` with `U_{α 0} ∩ ⋯ ∩ U_{α m} ≠ ∅`, of the summands
`Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`: the printed index set of Definition 2.2.3(iv). Any
family `f` is allowed. -/
def cechNerveDegreeIsoNonempty {I : Type} {U : I → CartesianSpace} {V : CartesianSpace}
    (f : ∀ i, U i ⟶ V) (m : ℕ) :
    Presheaf.cechNerve f ⋙ (evaluation SimplexCategoryᵒᵖ (Type)).obj (op ⦋m⦌) ≅
      ∐ fun α : {α : Fin (m + 1) → I // (⋂ k, Set.range (f (α k))).Nonempty} =>
        Presheaf.cechSummand f α.1 :=
  (asIso (Presheaf.cechNerveComparison f ⦋m⦌)).symm ≪≫
    (Presheaf.cechRestrictIso f m _ fun α => (exists_cechCone_iff_nonempty_iInter f α).1).symm

/-- The Čech nerves that `SimplicialPresheaf.IsInfinitySheaf CartesianSpace.goodOpenCover` tests:
for every covering family `S` of `V` (indexed by `S.uncurry`), degree `m` of its Čech nerve is
the coproduct over the multi-indices whose members have images that meet, as printed (⸤≠ ∅⸥). -/
theorem nonempty_goodOpenCover_cechNerveDegreeIso {V : CartesianSpace} (m : ℕ) :
    ∀ S ∈ goodOpenCover.coverings V, Nonempty (Presheaf.cechNerve (fun i : S.uncurry => i.1.2) ⋙
        (evaluation SimplexCategoryᵒᵖ (Type)).obj (op ⦋m⦌) ≅
      ∐ fun α : {α : Fin (m + 1) → S.uncurry // (⋂ k, Set.range (α k).1.2).Nonempty} =>
        Presheaf.cechSummand (fun i : S.uncurry => i.1.2) α.1) :=
  fun S _ => ⟨cechNerveDegreeIsoNonempty (fun i : S.uncurry => i.1.2) m⟩

end CartesianSpace
