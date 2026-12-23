/-
The pins of the cells with degenerate ends.
-/
import Canon.FusionFieldTheory.Proofs.Extension.EdgeLift
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The pins of cells with degenerate ends

Let cells over an edge of the first direction have degenerate ends at one object and lift them
along one path to arrows of another. As pinned cells, at any index, their two columns in the
first direction are one and do not depend on the cell: they only see the path.

* `FusionFieldTheory.Extension.vertexApp_cellPins_degenerateLift`: **one column.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

/-- Maps into a homotopy fibre product through two maps of cospans agree when their components
do. -/
theorem comp_hoPullback_map_congr {T X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{0}} {f : X₁ ⟶ Z₁} {g : Y₁ ⟶ Z₁}
    {f' : X₂ ⟶ Z₂} {g' : Y₂ ⟶ Z₂} {φ φ' : T ⟶ hoPullback f g} {α α' : X₁ ⟶ X₂} {β β' : Y₁ ⟶ Y₂}
    {γ γ' : Z₁ ⟶ Z₂} {h₁ : f ≫ γ = α ≫ f'} {h₂ : g ≫ γ = β ≫ g'} {h₁' : f ≫ γ' = α' ≫ f'}
    {h₂' : g ≫ γ' = β' ≫ g'}
    (ha : φ ≫ hoPullback.fst f g ≫ α = φ' ≫ hoPullback.fst f g ≫ α')
    (hb : φ ≫ hoPullback.snd f g ≫ β = φ' ≫ hoPullback.snd f g ≫ β')
    (hc : φ ≫ hoPullback.path f g ≫ (ihom Δ[1]).map γ =
      φ' ≫ hoPullback.path f g ≫ (ihom Δ[1]).map γ') :
    φ ≫ hoPullback.map α β γ h₁ h₂ = φ' ≫ hoPullback.map α' β' γ' h₁' h₂' :=
  hoPullback.hom_ext (by simpa using ha) (by simpa using hb) (by simpa using hc)

/-- A component after two maps which respect it. -/
theorem component_comp {A B C SA SB SC : SSet.{0}} {Q : A ⟶ B} {R : B ⟶ C}
    {sA : A ⟶ SA} {sB : B ⟶ SB} {sC : C ⟶ SC} {β : SA ⟶ SB} {β' : SB ⟶ SC}
    (hQ : Q ≫ sB = sA ≫ β) (hR : R ≫ sC = sB ≫ β') : (Q ≫ R) ≫ sC = sA ≫ β ≫ β' := by
  rw [Category.assoc, hR, reassoc_of% hQ]

/-- A component of a point after a map which respects it. -/
theorem component_of_comp {T A C SA SC : SSet.{0}} {φ : T ⟶ A} {P : A ⟶ C} {sA : A ⟶ SA}
    {sC : C ⟶ SC} {c : T ⟶ SA} {β : SA ⟶ SC} (h : φ ≫ sA = c) (hP : P ≫ sC = sA ≫ β) :
    (φ ≫ P) ≫ sC = c ≫ β := by
  rw [Category.assoc, hP, reassoc_of% h]

/-- A path of equal ends after maps on both factors and a projection. -/
theorem lift_comp_tensor_comp {S B C E F G : SSet.{0}} {g : S ⟶ B} {f : B ⟶ C} {e : C ⟶ E}
    {t : (E ⊗ E : SSet.{0}) ⟶ F} {π : F ⟶ G} {q : E ⟶ G}
    (h : t ≫ π = fst E E ≫ q ∨ t ≫ π = snd E E ≫ q) :
    lift g g ≫ (f ⊗ₘ f) ≫ ((e ⊗ₘ e) ≫ t) ≫ π = g ≫ f ≫ e ≫ q := by
  rcases h with h | h <;> simp [h]

/-- A path moved along three maps. -/
theorem ofHom_map_map_map {B C E F : SSet.{0}} {e : Δ[1] ⟶ B} {m : B ⟶ C} {d : C ⟶ E} {π : E ⟶ F}
    {r : Δ[1] ⟶ F} (h : e ≫ m ≫ d ≫ π = r) :
    ((pathSpace.ofHom e ≫ (ihom Δ[1]).map m) ≫ (ihom Δ[1]).map d) ≫ (ihom Δ[1]).map π =
      pathSpace.ofHom r := by
  rw [pathSpace.ofHom_map, pathSpace.ofHom_map, pathSpace.ofHom_map, Category.assoc,
    Category.assoc, h]

section Columns

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {T : SSet.{0}} {b : SimplexCategoryᵒᵖ}

/-- A column of a pinned cell is determined by its mark and its path. -/
theorem pinned_column_congr
    {φ φ' : T ⟶ hoPullback (((vertexLeg Y).app (op ⦋1⦌)).app b) (((markLeg Y).app (op ⦋1⦌)).app b)}
    {v w : Fin 2}
    {s₀ : T ⟶ ((vertexRows (Bridge.discreteSpace (levelPoint Y 0))).obj (op ⦋1⦌)).obj b}
    {p₀ : T ⟶ pathSpace (((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj b)}
    (hs₁ : φ ≫ hoPullback.snd _ _ = s₀) (hs₂ : φ' ≫ hoPullback.snd _ _ = s₀)
    (hs₀ : s₀ ≫ vertexPower.π (op ⦋1⦌) _ v = s₀ ≫ vertexPower.π (op ⦋1⦌) _ w)
    (hp₁ : φ ≫ hoPullback.path _ _ = p₀) (hp₂ : φ' ≫ hoPullback.path _ _ = p₀)
    (hp₀ : p₀ ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v) =
      p₀ ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ w)) :
    φ ≫ vertexApp (Bridge.pinned Y) (op ⦋1⦌) b v =
      φ' ≫ vertexApp (Bridge.pinned Y) (op ⦋1⦌) b w := by
  have hs : φ ≫ hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) _ v =
      φ' ≫ hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) _ w := by
    rw [reassoc_of% hs₁, reassoc_of% hs₂, hs₀]
  have hp : φ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v) =
      φ' ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ w) := by
    rw [reassoc_of% hp₁, reassoc_of% hp₂, hp₀]
  have hf : ∀ (χ : T ⟶ hoPullback (((vertexLeg Y).app (op ⦋1⦌)).app b)
        (((markLeg Y).app (op ⦋1⦌)).app b)) (c : Fin 2),
      χ ≫ hoPullback.fst _ _ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app b =
        (χ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ c)) ≫
          pathSpace.ev _ 0 := fun χ c ↦ by
    rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← hoPullback.condition₀_assoc]
    exact congrArg (χ ≫ hoPullback.fst _ _ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌)
      (fun u : Fin 2 ↦ (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ u).op).app b) c).symm
  let γ : ∀ c : Fin 2, ((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj b ⟶
      ((vertexRows (Y _⦋0⦌)).obj (op ⦋0⦌)).obj b :=
    fun c ↦ ((vertexRows (Y _⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app b
  have hπ : IsIso (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌).obj b) (0 : Fin 1)) :=
    ⟨vertexPower.lift (op ⦋0⦌) fun _ ↦ 𝟙 _, vertexPower.hom_ext fun u ↦ by
      obtain rfl : u = 0 := Subsingleton.elim (α := Fin 1) u 0
      rw [Category.assoc, vertexPower.lift_π, Category.comp_id, Category.id_comp],
      vertexPower.lift_π _ _⟩
  refine comp_hoPullback_map_congr
    (h₁ := (NatTrans.congr_app ((vertexLeg Y).naturality _) b).symm)
    (h₂ := (NatTrans.congr_app ((markLeg Y).naturality _) b).symm)
    (h₁' := (NatTrans.congr_app ((vertexLeg Y).naturality _) b).symm)
    (h₂' := (NatTrans.congr_app ((markLeg Y).naturality _) b).symm)
    ((hf φ v).trans ((congrArg (· ≫ _) hp).trans (hf φ' w).symm))
    ?_ ?_
  · refine vertexPower.hom_ext fun u ↦ ?_
    obtain rfl : u = 0 := Subsingleton.elim (α := Fin 1) u 0
    exact hs
  · refine (cancel_mono ((ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)))).1 ?_
    have hc : ∀ c : Fin 2, γ c ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) =
        vertexPower.π (op ⦋1⦌) _ c := fun c ↦ rfl
    simp only [Category.assoc, ← Functor.map_comp]
    exact hp

end Columns

variable {X : NUpleSimplicialSpace.{0} 3} {x x' : X.Obj} (γ : SSet.Edge x x')

/-- The arrows with the last index fixed keep the point of their two objects. -/
theorem homSpaceAppend_snd (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (homSpaceAppend (n := 1) ⦋0⦌ X x' x').app k ≫
        hoPullback.snd ((lift (((atLast ⦋0⦌ X).curry).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (((atLast ⦋0⦌ X).curry).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
          ((lift (NUpleSimplicialSpace.objPoint (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X x'))
            (NUpleSimplicialSpace.objPoint (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X x'))).app k) =
      hoPullback.snd ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
            ((appendIndex ⦋0⦌).op.obj k))
          ((lift (X.objPoint x') (X.objPoint x')).app ((appendIndex ⦋0⦌).op.obj k)) ≫ 𝟙 _ := by
  dsimp only [homSpaceAppend, hoPullbackFunctor.map]
  exact hoPullback.map_snd _ _ _ _ _

/-- The arrows with the last index fixed move the paths along the comparison. -/
theorem homSpaceAppend_path (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (homSpaceAppend (n := 1) ⦋0⦌ X x' x').app k ≫
        hoPullback.path ((lift (((atLast ⦋0⦌ X).curry).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (((atLast ⦋0⦌ X).curry).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
          ((lift (NUpleSimplicialSpace.objPoint (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X x'))
            (NUpleSimplicialSpace.objPoint (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X x'))).app k) =
      hoPullback.path ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
            ((appendIndex ⦋0⦌).op.obj k))
          ((lift (X.objPoint x') (X.objPoint x')).app ((appendIndex ⦋0⦌).op.obj k)) ≫
        (ihom Δ[1]).map ((appendCurry ⦋0⦌ X (op ⦋0⦌)).app k ⊗ₘ
          (appendCurry ⦋0⦌ X (op ⦋0⦌)).app k) := by
  dsimp only [homSpaceAppend, hoPullbackFunctor.map]
  exact hoPullback.map_path _ _ _ _ _

/-- The pinned cells of arrows have the marks of the two objects. -/
theorem cellPins_app_snd (l : SimplexCategoryᵒᵖ) :
    (cellPins ⦋0⦌ x' x').app l ≫
        hoPullback.snd (((vertexLeg ((atLast ⦋0⦌ X).cells 1)).app (op ⦋1⦌)).app l)
          (((markLeg ((atLast ⦋0⦌ X).cells 1)).app (op ⦋1⦌)).app l) =
      hoPullback.snd ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
            ((appendIndex ⦋0⦌).op.obj (op ((onePlace 0).obj l.unop))))
          ((lift (X.objPoint x') (X.objPoint x')).app
            ((appendIndex ⦋0⦌).op.obj (op ((onePlace 0).obj l.unop)))) ≫
        𝟙 _ ≫ (pairMark (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X x') (appendObj ⦋0⦌ X x')).app l :=
  component_comp (homSpaceAppend_snd (op ((onePlace 0).obj l.unop)))
    (by
      dsimp only [pairPins, hoPullbackFunctor.map]
      exact hoPullback.map_snd _ _ _ _ _)

/-- The pinned cells of arrows have the paths of their ends. -/
theorem cellPins_app_path (l : SimplexCategoryᵒᵖ) :
    (cellPins ⦋0⦌ x' x').app l ≫
        hoPullback.path (((vertexLeg ((atLast ⦋0⦌ X).cells 1)).app (op ⦋1⦌)).app l)
          (((markLeg ((atLast ⦋0⦌ X).cells 1)).app (op ⦋1⦌)).app l) =
      hoPullback.path ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
            ((appendIndex ⦋0⦌).op.obj (op ((onePlace 0).obj l.unop))))
          ((lift (X.objPoint x') (X.objPoint x')).app
            ((appendIndex ⦋0⦌).op.obj (op ((onePlace 0).obj l.unop)))) ≫
        (ihom Δ[1]).map ((appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop)) ⊗ₘ
          (appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop))) ≫
        (ihom Δ[1]).map ((endsInv (atLast ⦋0⦌ X)).app l) :=
  component_comp (homSpaceAppend_path (op ((onePlace 0).obj l.unop)))
    (by
      dsimp only [pairPins, hoPullbackFunctor.map]
      exact hoPullback.map_path _ _ _ _ _)

/-- **One column.** The two columns of the pinned cells of lifts along one path do not depend on
the cell. -/
theorem vertexApp_cellPins_degenerateLift {l : SimplexCategoryᵒᵖ}
    {a a' : ((X.curry.obj (op ⦋1⦌)).obj
      (op ((appendIndex (n := 1) ⦋0⦌).obj ((onePlace 0).obj l.unop)))) _⦋0⦌}
    (h : HasDegenerateEnds x x _ a) (h' : HasDegenerateEnds x x _ a') (v w : Fin 2) :
    (vertexApp (Bridge.pinned ((atLast ⦋0⦌ X).cells 1)) (op ⦋1⦌) l v).app (op ⦋0⦌)
        (((cellPins ⦋0⦌ x' x').app l).app (op ⦋0⦌) (degenerateLift γ γ h)) =
      (vertexApp (Bridge.pinned ((atLast ⦋0⦌ X).cells 1)) (op ⦋1⦌) l w).app (op ⦋0⦌)
        (((cellPins ⦋0⦌ x' x').app l).app (op ⦋0⦌) (degenerateLift γ γ h')) := by
  let Z : NUpleSimplicialSpace.{0} 2 := atLast ⦋0⦌ X
  let k := (appendIndex (n := 1) ⦋0⦌).obj ((onePlace 0).obj l.unop)
  let A : ∀ {c} (_ : HasDegenerateEnds x x (op k) c), Δ[0] ⟶ (X.homSpace x' x').obj (op k) :=
    fun {c} hc ↦ SSet.yonedaEquiv.symm (degenerateLift γ γ hc)
  let P : (X.homSpace x' x').obj (op k) ⟶ ((Bridge.pinned (Z.cells 1)).obj (op ⦋1⦌)).obj l :=
    (cellPins ⦋0⦌ x' x').app l
  suffices A h ≫ P ≫ vertexApp (Bridge.pinned (Z.cells 1)) (op ⦋1⦌) l v =
      A h' ≫ P ≫ vertexApp (Bridge.pinned (Z.cells 1)) (op ⦋1⦌) l w by
    have e := congrArg SSet.yonedaEquiv this
    simp only [A, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at e
    exact e
  rw [← Category.assoc, ← Category.assoc]
  have hA : ∀ {c} (hc : HasDegenerateEnds x x (op k) c), A hc =
      hoPullback.mk (SSet.const c) (𝟙 Δ[0])
        (pathSpace.ofHom (endsPath γ γ) ≫ (ihom Δ[1]).map (endsMap (op k)))
        (hc.trans (endsPath_ev_zero γ γ (op k)).symm) (endsPath_ev_one γ γ (op k)) :=
    fun {c} hc ↦ SSet.yonedaEquiv.symm_apply_apply _
  let β : Δ[0] ⟶ ((marksRow (Z.cells 1) (op ⦋1⦌)).obj l) :=
    (pairMark Z (appendObj ⦋0⦌ X x') (appendObj ⦋0⦌ X x')).app l
  let δ : ((X.curry.obj (op ⦋0⦌)).obj (op k) ⊗ (X.curry.obj (op ⦋0⦌)).obj (op k) : SSet.{0}) ⟶
      ((vertexRows ((Z.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj l :=
    ((appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop)) ⊗ₘ
      (appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop))) ≫ (endsInv Z).app l
  have hC : ∀ {c} (hc : HasDegenerateEnds x x (op k) c),
      (A hc ≫ P) ≫ hoPullback.snd (((vertexLeg (Z.cells 1)).app (op ⦋1⦌)).app l)
        (((markLeg (Z.cells 1)).app (op ⦋1⦌)).app l) = 𝟙 _ ≫ 𝟙 _ ≫ β ∧
      (A hc ≫ P) ≫ hoPullback.path (((vertexLeg (Z.cells 1)).app (op ⦋1⦌)).app l)
          (((markLeg (Z.cells 1)).app (op ⦋1⦌)).app l) =
        (pathSpace.ofHom (endsPath γ γ) ≫ (ihom Δ[1]).map (endsMap (op k))) ≫
          (ihom Δ[1]).map δ := fun {c} hc ↦ by
    rw [hA]
    exact ⟨component_of_comp (hoPullback.mk_snd _ _ _ _ _) (cellPins_app_snd l),
      (component_of_comp (hoPullback.mk_path _ _ _ _ _) (cellPins_app_path l)).trans
        (congrArg (_ ≫ ·) ((ihom Δ[1]).map_comp _ _).symm)⟩
  have hβ : ∀ u : Fin 2, β ≫ vertexPower.π (op ⦋1⦌) _ u =
      SSet.const (Y := discrete.obj (levelPoint (Z.cells 1) 0))
        (objMark (n := 0) Z (appendObj ⦋0⦌ X x')) := fun u ↦ by
    fin_cases u <;> rfl
  have hδ : ∀ u : Fin 2, endsPath γ γ ≫ endsMap (op k) ≫ δ ≫ vertexPower.π (op ⦋1⦌) _ u =
      SSet.yonedaEquiv.symm γ.edge ≫ X.map (toZero ((consFunctor 2).obj (⦋0⦌, k))).op ≫
        (appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop)) ≫
          (placeInv Z (op ⦋0⦌)).app l := fun u ↦ by
    refine lift_comp_tensor_comp (g := SSet.yonedaEquiv.symm γ.edge)
      (f := X.map (toZero ((consFunctor 2).obj (⦋0⦌, k))).op)
      (e := (appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop)))
      (t := (endsInv Z).app l) (π := vertexPower.π (op ⦋1⦌) _ u)
      (q := (placeInv Z (op ⦋0⦌)).app l) ?_
    match u with
    | (0 : Fin 2) => exact Or.inl (vertexPower.lift_π _ _)
    | (1 : Fin 2) => exact Or.inr (vertexPower.lift_π _ _)
  have hpath : ∀ u : Fin 2,
      ((pathSpace.ofHom (endsPath γ γ) ≫ (ihom Δ[1]).map (endsMap (op k))) ≫ (ihom Δ[1]).map δ) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ u) =
      pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge ≫
        X.map (toZero ((consFunctor 2).obj (⦋0⦌, k))).op ≫
          (appendCurry ⦋0⦌ X (op ⦋0⦌)).app (op ((onePlace 0).obj l.unop)) ≫
            (placeInv Z (op ⦋0⦌)).app l) := fun u ↦
    ofHom_map_map_map (hδ u)
  have hmark : ∀ u : Fin 2, (𝟙 _ ≫ 𝟙 _ ≫ β) ≫ vertexPower.π (op ⦋1⦌) _ u =
      SSet.const (Y := discrete.obj (levelPoint (Z.cells 1) 0))
        (objMark (n := 0) Z (appendObj ⦋0⦌ X x')) := fun u ↦
    (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.id_comp _))).trans (hβ u)
  exact pinned_column_congr (hC h).1 (hC h').1 ((hmark v).trans (hmark w).symm) (hC h).2 (hC h').2
    ((hpath v).trans (hpath w).symm)

end FusionFieldTheory.Extension
