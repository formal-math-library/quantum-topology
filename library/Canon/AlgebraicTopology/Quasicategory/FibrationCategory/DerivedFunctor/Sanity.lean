import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.DerivedFunctor
import Canon.CategoryTheory.Endofunctor.Coalgebra.Sanity

universe u

open CategoryTheory SimplicialCategory
open MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial

namespace SSet

open Endofunctor.CoalgebraSanity (Thin Sep thinPullback sep_tensor thinNerve thinPoint)
open Endofunctor.CoalgebraSanity (expIhom expSHom ExpData expIhom_ev_curry evS_evVertex evS_toE)
open Endofunctor.CoalgebraSanity (pair pt eq_pt comp_app_apply const_app_zero lift_const_ev_app)
open Endofunctor.CoalgebraSanity (pullbackVertex pullbackVertex_fst pullbackVertex_snd
  pullback_cond_app pullback_ext')
open Endofunctor.CoalgebraSanity (edgeMap edgeMap_zero edgeMap_one vtx_yonedaEquiv
  yonedaEquiv_symm_comp' yonedaEquiv_symm_app_zero)

namespace DerivedFunctorSanity

/-- Restricting an exponential along `r` amounts to precomposing the uncurried map with `r`. -/
private theorem curry_eHomWhiskerRight {K K' L M : SSet.{u}} (r : K' ⟶ K)
    (m : K ⊗ L ⟶ M) :
    curry m ≫ eHomWhiskerRight SSet r M = curry (r ▷ L ≫ m) := by
  ext i w
  refine Functor.functorHom_ext fun j a => ?_
  ext z
  rfl

/-- The form of `curry_eHomWhiskerRight` with a further map composed on the right. -/
private theorem curry_eHomWhiskerRight_assoc {K K' L M N : SSet.{u}} (r : K' ⟶ K)
    (m : K ⊗ L ⟶ M) (t : sHom K' M ⟶ N) :
    curry m ≫ eHomWhiskerRight SSet r M ≫ t = curry (r ▷ L ≫ m) ≫ t := by
  refine (Category.assoc _ _ _).symm.trans ?_
  exact curry_eHomWhiskerRight r m =≫ t

/-- Currying the second projection gives the map `M ⟶ M^{Δ⁰}` of constants. -/
private theorem toEHomStdSimplexZero_eq (M : SSet.{u}) :
    M.toEHomStdSimplexZero = curry (snd _ _) := by
  ext
  rfl

/-- Precomposing the map of constants `M ⟶ M^{Δ⁰}` with `r`. -/
private theorem comp_curry_snd {L M : SSet.{u}} (r : L ⟶ M) :
    r ≫ curry (snd Δ[0] M) = curry (snd Δ[0] L ≫ r) := by
  simp only [← curry_natural_left, whiskerLeft_snd]

/-- The restriction of an uncurried unit to the vertex `v` of `Δ¹`. -/
private theorem restrict_unit {S T : SSet.{u}} (v : Δ[0] ⟶ Δ[1]) (θ : Δ[1] ⊗ S ⟶ T) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ S ◁ v ▷ Δ[0] ≫
        lift (snd S (Δ[1] ⊗ Δ[0]) ≫ fst Δ[1] Δ[0]) (fst S (Δ[1] ⊗ Δ[0])) ≫ θ =
      v ▷ S ≫ θ := by
  simp only [← Category.assoc]
  congr 1

/-- The restriction of the uncurried form of `κ`. -/
private theorem restrict_snd {S T : SSet.{u}} (κ : S ⟶ T) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ S ◁ snd Δ[0] Δ[0] ≫ fst S Δ[0] ≫ κ =
      snd Δ[0] S ≫ κ := by
  rw [whiskerLeft_fst_assoc, lift_fst_assoc]

/-- The restriction of the uncurried form of the composite `κ ∘ r`. -/
private theorem restrict_snd_F {R S T : SSet.{u}} (r : S ⟶ R) (κ : R ⟶ T) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ S ◁ snd Δ[0] Δ[0] ≫
        r ▷ Δ[0] ≫ fst R Δ[0] ≫ κ =
      snd Δ[0] S ≫ r ≫ κ := by
  rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc, lift_fst_assoc]

/-- The same as `restrict_snd`, with the currying of `κ` still written out. -/
private theorem restrict_snd' {S T : SSet.{u}} (κ : S ⟶ T) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ uncurry (uncurry
        (curry (snd Δ[0] Δ[0] ≫ curry (fst S Δ[0] ≫ κ)))) =
      snd Δ[0] S ≫ κ := by
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
  exact restrict_snd κ

/-- A vertex of a comma satisfies two equations, one for each end of its arrow. -/
private theorem comma_condition {S T M : SSet.{u}} {a : S ⟶ M} {b : T ⟶ M}
    (v : Δ[0] ⟶ comma a b) :
    v ≫ comma.toArrow a b ≫ M.evVertex 0 =
        v ≫ comma.toProd a b ≫ fst _ _ ≫ a ≫ M.toEHomStdSimplexZero ∧
      v ≫ comma.toArrow a b ≫ M.evVertex 1 =
        v ≫ comma.toProd a b ≫ snd _ _ ≫ b ≫ M.toEHomStdSimplexZero := by
  refine ⟨v ≫= ?_, v ≫= ?_⟩
  · rw [← lift_fst (M.evVertex 0) (M.evVertex 1), ← tensorHom_fst (a ≫ _) (b ≫ _)]
    exact pullback.condition_assoc _
  · rw [← lift_snd (M.evVertex 0) (M.evVertex 1), ← tensorHom_snd (a ≫ _) (b ≫ _)]
    exact pullback.condition_assoc _

/-- If `Y` is terminal, then `Y ⟶ 𝟙_` is a trivial fibration. -/
private theorem trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  haveI : IsIso (toUnit Y) := isIso_of_isTerminal hY isTerminalTensorUnit (toUnit Y)
  refine MorphismProperty.rlp_of_isIso _ _

/-- There is at most one map from `Z` into a product of two terminal simplicial sets. -/
private theorem hom_ext_tensor_of_isTerminal {S T Z : SSet.{u}} (hS : IsTerminal S)
    (hT : IsTerminal T) (r s : Z ⟶ S ⊗ T) : r = s := by
  apply CartesianMonoidalCategory.hom_ext
  · exact hS.hom_ext _ _
  · exact hT.hom_ext _ _

/-- The product of two terminal simplicial sets is again terminal. -/
private noncomputable def isTerminalTensor {S T : SSet.{u}} (hS : IsTerminal S)
    (hT : IsTerminal T) : IsTerminal (S ⊗ T) :=
  IsTerminal.ofUniqueHom (fun Z => lift (hS.from Z) (hT.from Z))
    fun _ _ => hom_ext_tensor_of_isTerminal hS hT _ _

/-- If `K`, `L`, `S` and `T` are terminal, so is any pullback of `K` and `L` over `S ⊗ T`. -/
private noncomputable def isTerminalPullback {K L S T : SSet.{u}} (r : K ⟶ S ⊗ T)
    (s : L ⟶ S ⊗ T) (hK : IsTerminal K) (hL : IsTerminal L) (hS : IsTerminal S)
    (hT : IsTerminal T) : IsTerminal (pullback r s) :=
  IsTerminal.ofUniqueHom
    (fun Z => pullback.lift (hK.from Z) (hL.from Z) (hom_ext_tensor_of_isTerminal hS hT _ _))
    fun _ _ => pullback.hom_ext (hK.hom_ext _ _) (hL.hom_ext _ _)

/-- In a terminal simplicial set, any vertex is initial. -/
private theorem isHomInitial_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) (y : Y _⦋0⦌) :
    IsHomInitial Y y := by
  intro _
  exact trivialFibrations_toUnit_of_isTerminal
    (isTerminalPullback _ _ (hY.isTerminalObj (ihom Δ[1]) Y)
      stdSimplex.isTerminalObj₀ hY hY)

/-- In a terminal simplicial set, any vertex is terminal. -/
private theorem isHomTerminal_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) (y : Y _⦋0⦌) :
    IsHomTerminal Y y := by
  intro _
  exact trivialFibrations_toUnit_of_isTerminal
    (isTerminalPullback _ _ (hY.isTerminalObj (ihom Δ[1]) Y)
      stdSimplex.isTerminalObj₀ hY hY)

/-- The comma of two maps between terminal simplicial sets is terminal. -/
private noncomputable def isTerminalComma {S T M : SSet.{u}} (a : S ⟶ M) (b : T ⟶ M)
    (hS : IsTerminal S) (hT : IsTerminal T) (hM : IsTerminal M) :
    IsTerminal (comma a b) := by
  unfold comma
  exact isTerminalPullback _ _ (hM.isTerminalObj (ihom Δ[1]) M)
    (isTerminalTensor hS hT) (hM.isTerminalObj (ihom Δ[0]) M)
    (hM.isTerminalObj (ihom Δ[0]) M)

/-- The vertices of the full simplicial subset on `good` are exactly those satisfying `good`. -/
private theorem mem_fullSubcomplex_zero {Y : SSet.{u}} (good : Y _⦋0⦌ → Prop)
    (y : Y _⦋0⦌) :
    y ∈ (fullSubcomplex Y good).obj (Opposite.op ⦋0⦌) ↔ good y := by
  refine ⟨fun hmem => ?_, fun hy => ?_⟩
  · have hid := hmem (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hid
    exact hid
  · intro t
    rw [Subsingleton.elim t (𝟙 _), op_id, Functor.map_id_apply]
    exact hy

/-- Distinct maps `L ⟶ Y` give distinct vertices of the exponential. -/
private theorem diagramVertex_injective {L Y : SSet.{u}} :
    Function.Injective (diagramVertex : (L ⟶ Y) → ((ihom L).obj Y) _⦋0⦌) := by
  intro r s hrs
  simp only [diagramVertex] at hrs
  have hcurried := curry_injective (yonedaEquiv.injective hrs)
  have hrestricted := lift (𝟙 L) (stdSimplex.isTerminalObj₀.from L) ≫= hcurried
  simpa using hrestricted

/-- If every edge in `S` is already an equivalence, then `𝟙 Q` is a localisation at `S`. -/
private theorem isLocalization_id_of_isIso {Q : QCat.{u}} (S : Set (Q.obj _⦋1⦌))
    (hS : ∀ ⦃a b : Q.obj _⦋0⦌⦄ (d : Edge a b), d.edge ∈ S →
      IsIso (Truncated.HomotopyCategory.homMk d.toTruncated)) :
    QCat.IsLocalization (𝟙 Q) S := by
  intro R
  let unitIso := NatIso.ofComponents (F := 𝟭 _)
    (G := (Bicategory.precomposing Q Q R).obj (𝟙 Q))
    (fun K => (Bicategory.leftUnitor K).symm) (fun t => Bicategory.leftUnitor_inv_naturality t)
  refine ⟨Functor.Full.of_iso unitIso, Functor.Faithful.of_iso unitIso,
    fun K => ⟨fun _ => ?_, fun _ => ⟨K, ⟨Bicategory.leftUnitor K⟩⟩⟩⟩
  intro a b d hd
  have hiso := hS d hd
  exact Iso.isIso_hom ((hoFunctor.map K.hom).toFunctor.mapIso (@asIso _ _ _ _ _ hiso))

/-- Those edges of `Q` that become isomorphisms in `ho(Q)`. -/
private def invertibleEdges (Q : QCat.{u}) : Set (Q.obj _⦋1⦌) :=
  {t | ∀ ⦃x y : Q.obj _⦋0⦌⦄ (d : Edge x y), d.edge = t →
    IsIso (Truncated.HomotopyCategory.homMk d.toTruncated)}

/-- Fibration data on the point: all edges are both weak equivalences and fibrations. -/
private noncomputable def pointData :
    FibrationData (QCat.point.{u}).obj where
  final := yonedaEquiv (𝟙 Δ[0])
  weakEquivalences := Set.univ
  fibrations := Set.univ

/-- Thinness passes to binary products, with the relation taken componentwise. -/
private def thinTensor {S T : SSet.{u}} (tS : Thin S) (tT : Thin T) : Thin (S ⊗ T) where
  R x y := tS.R x.1 y.1 ∧ tT.R x.2 y.2
  sep := sep_tensor tS.sep tT.sep
  rel e := ⟨tS.rel e.1, tT.rel e.2⟩
  trans r r' := ⟨tS.trans r.1 r'.1, tT.trans r.2 r'.2⟩
  lift _ hm := lift (tS.lift _ fun e => (hm e).1) (tT.lift _ fun e => (hm e).2)
  lift_app _ _ x := Prod.ext (tS.lift_app _ _ x) (tT.lift_app _ _ x)

/-- The endpoints of the universal edge of `Δ¹` are its vertices `0` and `1`. -/
private theorem vtx_ι (j : Fin 2) :
    Endofunctor.CoalgebraSanity.vtx (yonedaEquiv (𝟙 Δ[1])) j =
      (stdSimplex.obj₀Equiv.symm j : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  rw [vtx_yonedaEquiv]
  rfl

/-- Any map of thin simplicial sets is monotone for their relations. -/
private theorem Thin.map_rel {S T : SSet.{u}} (tS : Thin S) (tT : Thin T) (m : S ⟶ T)
    {x y : S _⦋0⦌} (hxy : tS.R x y) : tT.R (m.app _ x) (m.app _ y) := by
  have hm := tT.rel_app (edgeMap tS hxy ≫ m) (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_ι, vtx_ι, comp_app_apply, comp_app_apply, edgeMap_zero, edgeMap_one] at hm
  exact hm

/-- If the mapping space from `x` to `y` in a thin simplicial set has a vertex, then `x` is
related to `y`. -/
private theorem Thin.rel_of_homSpace {Y : SSet.{u}} (tY : Thin Y) {x y : Y _⦋0⦌}
    (m : (homSpace Y x y) _⦋0⦌) : tY.R x y := by
  let bdry : (ihom Δ[1]).obj Y ⟶ Y ⊗ Y :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y)
  let corner : Δ[0] ⟶ Y ⊗ Y := lift (const x) (const y)
  change (pullback bdry corner) _⦋0⦌ at m
  have hm := pullback_cond_app bdry corner m
  have hx : (expIhom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm 0)
      ((pullback.fst bdry corner).app _ m) = x :=
    (lift_const_ev_app _ _).symm.trans
      ((congrArg Prod.fst hm).trans (const_app_zero (X := Δ[0]) _ _))
  have hy : (expIhom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm 1)
      ((pullback.fst bdry corner).app _ m) = y :=
    (lift_const_ev_app _ _).symm.trans
      ((congrArg Prod.snd hm).trans (const_app_zero (X := Δ[0]) _ _))
  have hxy :=
    (expIhom Δ[1] Y).rel_ev tY ((pullback.fst bdry corner).app _ m) (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_ι, vtx_ι, hx, hy] at hxy
  exact hxy

/-- For `x` related to `y` in a thin simplicial set, the mapping space `Map(x, y)` is
contractible. -/
private theorem Thin.contractible_homSpace {Y : SSet.{u}} (tY : Thin Y) {x y : Y _⦋0⦌}
    (hxy : tY.R x y) : trivialFibrations (toUnit (homSpace Y x y)) := by
  let H := expIhom Δ[1] Y
  let bdry : (ihom Δ[1]).obj Y ⟶ Y ⊗ Y :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y)
  let corner : Δ[0] ⟶ Y ⊗ Y := lift (const x) (const y)
  change trivialFibrations (toUnit (pullback bdry corner))
  have hbdry (e : ((ihom Δ[1]).obj Y) _⦋0⦌) : bdry.app _ e =
      pair (H.ev (stdSimplex.obj₀Equiv.symm 0) e) (H.ev (stdSimplex.obj₀Equiv.symm 1) e) :=
    Prod.ext (lift_const_ev_app _ e) (lift_const_ev_app _ e)
  have hcorner (o : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ o = pair x y :=
    Prod.ext (const_app_zero (X := Δ[0]) x o) (const_app_zero (X := Δ[0]) y o)
  -- The arrow under a vertex of the mapping space runs from `x` to `y`.
  have hrun (m : (pullback bdry corner) _⦋0⦌) :
      H.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry corner).app _ m) = x ∧
        H.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry corner).app _ m) = y := by
    have hm := pullback_cond_app bdry corner m
    rw [hbdry, hcorner] at hm
    exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
  -- So any two vertices agree.
  have hsub (m m' : (pullback bdry corner) _⦋0⦌) : m = m' := pullback_ext'
    (H.ext₀ tY.sep fun v => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j
      · exact (hrun m).1.trans (hrun m').1.symm
      · exact (hrun m).2.trans (hrun m').2.symm)
    ((eq_pt _).trans (eq_pt _).symm)
  -- And the edge given by `hxy` is a vertex.
  let d := edgeMap tY hxy
  have hx : H.ev (stdSimplex.obj₀Equiv.symm 0) (H.vert d) = x := by
    rw [ExpData.ev_vert, edgeMap_zero]
  have hy : H.ev (stdSimplex.obj₀Equiv.symm 1) (H.vert d) = y := by
    rw [ExpData.ev_vert, edgeMap_one]
  let m₀ : (pullback bdry corner) _⦋0⦌ := pullbackVertex (H.vert d) pt (by
    rw [hbdry, hcorner, hx, hy])
  have tP : Thin (pullback bdry corner) :=
    thinPullback _ _ (H.thin tY) thinPoint (sep_tensor tY.sep tY.sep)
  have hP : IsTerminal (pullback bdry corner) := IsTerminal.ofUniqueHom
    (fun Z => tP.lift (fun _ => m₀) fun _ => tP.refl _) fun Z r => tP.sep _ _ fun z => hsub _ _
  exact trivialFibrations_toUnit_of_isTerminal hP

section Comma

variable {E F B : SSet.{u}}
variable (p : E ⟶ B) (q : F ⟶ B)

/-- Thinness passes to commas. -/
private noncomputable def thinComma (tE : Thin E) (tF : Thin F) (tB : Thin B) :
    Thin (comma p q) :=
  thinPullback _ _ ((expSHom Δ[1] B).thin tB) (thinTensor tE tF)
    (sep_tensor ((expSHom Δ[0] B).thin tB).sep ((expSHom Δ[0] B).thin tB).sep)

/-- A vertex of a comma over `(e, f)` has an arrow with source `p e` and target `q f`. -/
private theorem comma_ev (z : (comma p q) _⦋0⦌) :
    (expSHom Δ[1] B).ev (stdSimplex.obj₀Equiv.symm 0) ((comma.toArrow p q).app _ z) =
        p.app _ ((comma.toProd p q).app _ z).1 ∧
      (expSHom Δ[1] B).ev (stdSimplex.obj₀Equiv.symm 1) ((comma.toArrow p q).app _ z) =
        q.app _ ((comma.toProd p q).app _ z).2 := by
  have hz := pullback_cond_app _ _ z
  have hleft := congrArg (fun o => (expSHom Δ[0] B).ev pt o.1) hz
  have hright := congrArg (fun o => (expSHom Δ[0] B).ev pt o.2) hz
  dsimp only at hleft hright
  constructor
  · exact (evS_evVertex B 0 _).symm.trans (hleft.trans (evS_toE B _))
  · exact (evS_evVertex B 1 _).symm.trans (hright.trans (evS_toE B _))

/-- Build a vertex of a comma out of an arrow of `B` and the two components it connects. -/
private noncomputable def commaVertex (tB : Thin B) (arr : (sHom Δ[1] B) _⦋0⦌)
    (x : E _⦋0⦌) (y : F _⦋0⦌)
    (hx : (expSHom Δ[1] B).ev (stdSimplex.obj₀Equiv.symm 0) arr = p.app _ x)
    (hy : (expSHom Δ[1] B).ev (stdSimplex.obj₀Equiv.symm 1) arr = q.app _ y) :
    (comma p q) _⦋0⦌ :=
  pullbackVertex arr (pair x y)
    (Prod.ext
      ((expSHom Δ[0] B).ext₀ tB.sep fun o => by
        rw [eq_pt o]
        exact (evS_evVertex B 0 arr).trans (hx.trans (evS_toE B _).symm))
      ((expSHom Δ[0] B).ext₀ tB.sep fun o => by
        rw [eq_pt o]
        exact (evS_evVertex B 1 arr).trans (hy.trans (evS_toE B _).symm)))

/-- For thin simplicial sets, a vertex of the comma is initial as soon as both of its components
are related to the corresponding components of every other vertex. -/
private theorem isHomInitial_comma (tE : Thin E) (tF : Thin F) (tB : Thin B)
    (o : (comma p q) _⦋0⦌)
    (ho : ∀ z : (comma p q) _⦋0⦌,
      tE.R ((comma.toProd p q).app _ o).1 ((comma.toProd p q).app _ z).1 ∧
        tF.R ((comma.toProd p q).app _ o).2 ((comma.toProd p q).app _ z).2) :
    IsHomInitial (comma p q) o := by
  intro z
  have hsource := Thin.map_rel tE tB p (ho z).1
  have htarget := Thin.map_rel tF tB q (ho z).2
  rw [← (comma_ev p q o).1, ← (comma_ev p q z).1] at hsource
  rw [← (comma_ev p q o).2, ← (comma_ev p q z).2] at htarget
  refine Thin.contractible_homSpace (thinComma p q tE tF tB) ⟨fun v => ?_, ho z⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨n, rfl⟩
  have hn : n = 0 ∨ n = 1 := by fin_cases n <;> decide
  rcases hn with rfl | rfl
  · exact hsource
  · exact htarget

/-- For thin simplicial sets, a vertex of the comma is terminal as soon as the components of every
other vertex are related to its own. -/
private theorem isHomTerminal_comma (tE : Thin E) (tF : Thin F) (tB : Thin B)
    (o : (comma p q) _⦋0⦌)
    (ho : ∀ z : (comma p q) _⦋0⦌,
      tE.R ((comma.toProd p q).app _ z).1 ((comma.toProd p q).app _ o).1 ∧
        tF.R ((comma.toProd p q).app _ z).2 ((comma.toProd p q).app _ o).2) :
    IsHomTerminal (comma p q) o := by
  intro z
  have hsource := Thin.map_rel tE tB p (ho z).1
  have htarget := Thin.map_rel tF tB q (ho z).2
  rw [← (comma_ev p q o).1, ← (comma_ev p q z).1] at hsource
  rw [← (comma_ev p q o).2, ← (comma_ev p q z).2] at htarget
  refine Thin.contractible_homSpace (thinComma p q tE tF tB) ⟨fun v => ?_, ho z⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨n, rfl⟩
  have hn : n = 0 ∨ n = 1 := by fin_cases n <;> decide
  rcases hn with rfl | rfl
  · exact hsource
  · exact htarget

end Comma

/-- Yoneda recovers a map `Δ⁰ ⟶ Y` from the image of the unique vertex. -/
private theorem yonedaEquiv_symm_app_pt {Z : SSet.{u}} (m : Δ[0] ⟶ Z) :
    yonedaEquiv.symm (m.app _ pt) = m := by
  have hval : m.app _ pt = yonedaEquiv m := by
    have hm := yonedaEquiv_symm_app_zero (yonedaEquiv m) pt
    rwa [Equiv.symm_apply_apply] at hm
  exact (Equiv.symm_apply_eq _).2 hval

/-- The value at `i` and `k` of the vertex classifying a transformation `α` is `α (i, k)`. -/
private theorem ev_ev_curry {S T : SSet.{u}} (θ : Δ[1] ⊗ S ⟶ T)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) (x : S _⦋0⦌) :
    (expIhom S T).ev x
        ((expSHom Δ[1] (sHom S T)).ev v
          ((curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ θ)) :
            Δ[0] ⟶ sHom Δ[1] (sHom S T)).app _ pt)) =
      θ.app _ (pair v x) := by
  refine (congrArg _ (expIhom_ev_curry _ v pt)).trans ?_
  exact expIhom_ev_curry _ x _

/-- The value at `k` of the vertex classifying a functor `G` is `G k`. -/
private theorem ev_curry_fst {S T : SSet.{u}} (m : S ⟶ T) (x : S _⦋0⦌) :
    (expIhom S T).ev x ((curry (fst S Δ[0] ≫ m) : Δ[0] ⟶ sHom S T).app _ pt) = m.app _ x := by
  exact expIhom_ev_curry _ x pt

/-- Contractible simplicial sets are inhabited: lift against `∅ ⟶ Δ⁰`. -/
private theorem nonempty_of_contractible {Z : SSet.{u}} (hZ : trivialFibrations (toUnit Z)) :
    Nonempty (Z _⦋0⦌) := by
  have hlift := hZ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have hcomm : CommSq (Subcomplex.isInitialBot.to Z) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit _) (toUnit _) :=
    ⟨Subsingleton.elim _ _⟩
  exact ⟨yonedaEquiv hcomm.lift⟩

/-- If the map classifying a vertex of a comma has second component `f`, then the second component
of the vertex is the value of `f`. -/
private theorem toProd_app_of_eq {S T M : SSet.{u}} {a : S ⟶ M} {b : T ⟶ M}
    (z : (comma a b) _⦋0⦌) {t : Δ[0] ⟶ T}
    (ht : yonedaEquiv.symm z ≫ comma.toProd a b ≫ snd _ _ = t) :
    ((comma.toProd a b).app _ z).2 = t.app _ pt := by
  subst ht
  exact congrArg (fun o => ((comma.toProd a b).app _ o).2) (yonedaEquiv_symm_app_zero z pt).symm

/-- The same statement for the first component. -/
private theorem toProd_app_of_eq' {S T M : SSet.{u}} {a : S ⟶ M} {b : T ⟶ M}
    (z : (comma a b) _⦋0⦌) {s : Δ[0] ⟶ S}
    (hs : yonedaEquiv.symm z ≫ comma.toProd a b ≫ fst _ _ = s) :
    ((comma.toProd a b).app _ z).1 = s.app _ pt := by
  subst hs
  exact congrArg (fun o => ((comma.toProd a b).app _ o).1) (yonedaEquiv_symm_app_zero z pt).symm

/-- Functors into the nerve of a preorder form a thin simplicial set. -/
private noncomputable def thinFun (L : SSet.{u}) (Q : Type u) [Preorder Q] :
    Thin (sHom L (nerve Q)) :=
  (expIhom L (nerve Q)).thin (thinNerve Q)

/-- The vertices `0` and `1` of `N(Fin 2)` are related, in this order. -/
private theorem thinNerve_zero_one : (thinNerve (Fin 2)).R
    (nerveEquiv.symm 0) (nerveEquiv.symm 1) := by
  change nerveEquiv (nerveEquiv.symm (0 : Fin 2)) ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Fin.zero_le _

end DerivedFunctorSanity

open DerivedFunctorSanity

namespace FibrationData

variable {X Y : SSet.{u}}

/-- Both the original weak equivalences `W` and the edges of `S` belong to `W_S`.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
theorem subset_localizeAt_weakEquivalences (Φ : FibrationData X) (A : X.Subcomplex) :
    Φ.weakEquivalences ⊆ (Φ.localizeAt A).weakEquivalences ∧
      A.obj (Opposite.op ⦋1⦌) ⊆ (Φ.localizeAt A).weakEquivalences := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · exact Set.mem_sInter.2 fun V hV => hV.1 ht
  · exact Set.mem_sInter.2 fun V hV => hV.2.1 ht

/-- The localisation `C_S` of an ∞-category of fibrant objects `C` is again one.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
theorem IsCategoryOfFibrantObjects.localizeAt {Φ : FibrationData X}
    (hΦ : Φ.IsCategoryOfFibrantObjects) (A : X.Subcomplex) :
    (Φ.localizeAt A).IsCategoryOfFibrantObjects := by
  refine ⟨⟨hΦ.toIsClassOfFibrations, ?_, ?_, ?_, ?_⟩, hΦ.isFibrant⟩
  · exact fun x => Set.mem_sInter.2 fun V hV => hV.2.2.1 x
  · intro x y z f g h hfgh
    refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
    · exact Set.mem_sInter.2 fun V hV =>
        (hV.2.2.2.1 hfgh).1 (Set.mem_sInter.1 ha V hV) (Set.mem_sInter.1 hb V hV)
    · exact Set.mem_sInter.2 fun V hV =>
        (hV.2.2.2.1 hfgh).2.1 (Set.mem_sInter.1 ha V hV) (Set.mem_sInter.1 hb V hV)
    · exact Set.mem_sInter.2 fun V hV =>
        (hV.2.2.2.1 hfgh).2.2 (Set.mem_sInter.1 ha V hV) (Set.mem_sInter.1 hb V hV)
  · intro x' x y' y f' v u f h τ₁ τ₂ hsq hfib hw hx hy hy'
    refine Set.mem_sInter.2 fun V hV => ?_
    exact hV.2.2.2.2 τ₁ τ₂ hsq hfib (Set.mem_sInter.1 hw V hV) hx hy hy'
  · intro x y f hy
    obtain ⟨m, i, r, hi, hr, hcomp⟩ := hΦ.factorization f hy
    exact ⟨m, i, r, (subset_localizeAt_weakEquivalences Φ A).1 hi, hr, hcomp⟩

/-- If `T` satisfies the axioms of a fibration category and every edge of `S` is a weak
equivalence to begin with, then `W_S = W`.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
theorem localizeAt_weakEquivalences_eq {Φ : FibrationData X} (hΦ : Φ.IsFibrationCategory)
    {A : X.Subcomplex} (hA : A.obj (Opposite.op ⦋1⦌) ⊆ Φ.weakEquivalences) :
    (Φ.localizeAt A).weakEquivalences = Φ.weakEquivalences := by
  refine Set.Subset.antisymm (fun t ht => ?_) (subset_localizeAt_weakEquivalences Φ A).1
  exact Set.mem_sInter.1 ht Φ.weakEquivalences (Set.mem_ofPred.2
    ⟨subset_rfl, hA, hΦ.id_mem_weakEquivalences, hΦ.twoOutOfThree,
      hΦ.weakEquivalences_of_isPullbackSquare⟩)

/-- Membership in `Hom^(lex,S)(C, D)`: the functor `G` has to be left exact and to invert, in
`ho(D)`, all edges of `S`.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
theorem diagramVertex_mem_lexFunctors_iff (Φ : FibrationData X) (Ψ : FibrationData Y)
    (A : X.Subcomplex) (m : X ⟶ Y) :
    diagramVertex m ∈ (Φ.lexFunctors Ψ A).obj (Opposite.op ⦋0⦌) ↔
      Φ.IsLeftExact Ψ m ∧ ∀ ⦃a b : X _⦋0⦌⦄ (d : Edge a b),
        d.edge ∈ A.obj (Opposite.op ⦋1⦌) → IsIso ((hoFunctor.map m).toFunctor.map
          (Truncated.HomotopyCategory.homMk d.toTruncated)) := by
  rw [lexFunctors]
  rw [mem_fullSubcomplex_zero]
  refine ⟨?_, fun hm => ⟨m, rfl, hm⟩⟩
  rintro ⟨m', heq, hm⟩
  cases diagramVertex_injective heq
  exact hm

/-- With `S = ⊥` no edge has to be inverted, so `Hom^lex(C, D)` has exactly the left exact functors
as vertices.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
theorem diagramVertex_mem_lexFunctors_bot_iff (Φ : FibrationData X) (Ψ : FibrationData Y)
    (m : X ⟶ Y) :
    diagramVertex m ∈ (Φ.lexFunctors Ψ ⊥).obj (Opposite.op ⦋0⦌) ↔ Φ.IsLeftExact Ψ m := by
  refine (diagramVertex_mem_lexFunctors_iff Φ Ψ ⊥ m).trans (and_iff_left ?_)
  intro a b d hd
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hd

end FibrationData

variable {C L D : QCat.{u}}

/-- For a right derived functor with unit `α`, the restriction of `α` to the vertex `0` of `Δ¹` is
`F`, and its restriction to the vertex `1` is `RF ∘ γ`.
Catalogue: ht-def-derived-functor-3. -/
theorem IsRightDerivedFunctor.unit {V : Set (C.obj _⦋1⦌)} {loc : C ⟶ L} {G : C ⟶ D}
    {RG : L ⟶ D} {θ : Δ[1] ⊗ C.obj ⟶ D.obj} (hR : IsRightDerivedFunctor V loc G RG θ) :
    stdSimplex.δ 1 ▷ C.obj ≫ θ = snd _ _ ≫ G.hom ∧
      stdSimplex.δ 0 ▷ C.obj ≫ θ = snd _ _ ≫ loc.hom ≫ RG.hom := by
  obtain ⟨-, -, -, -, z, harr, hprod, -⟩ := hR
  obtain ⟨src, tgt⟩ := comma_condition (yonedaEquiv.symm z)
  have hpt : yonedaEquiv.symm z ≫ comma.toProd _ _ ≫ fst _ _ = 𝟙 _ := by
    apply stdSimplex.isTerminalObj₀.hom_ext
  rw [reassoc_of% harr, evVertex, toEHomStdSimplexZero_eq] at src tgt
  -- the equation at the vertex `0`
  erw [curry_eHomWhiskerRight] at src
  rw [reassoc_of% hpt] at src
  erw [comp_curry_snd] at src
  -- the equation at the vertex `1`
  erw [curry_eHomWhiskerRight] at tgt
  rw [reassoc_of% hprod] at tgt
  erw [curry_eHomWhiskerRight_assoc] at tgt
  erw [comp_curry_snd] at tgt
  -- pass to the uncurried maps
  replace src := congrArg (fun k => uncurry (uncurry k)) src
  replace tgt := congrArg (fun k => uncurry (uncurry k)) tgt
  simp only [uncurry_curry, uncurry_natural_left] at src tgt
  rw [← stdSimplex.δ_one_eq_const] at src
  rw [← stdSimplex.δ_zero_eq_const] at tgt
  constructor
  · simpa only [restrict_unit, restrict_snd] using
      lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= src
  · simpa only [restrict_snd_F, restrict_unit] using
      lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= tgt

/-- Whenever a right derived functor along `γ` exists, `γ` inverts the class `W`.
Catalogue: ht-def-derived-functor-3. -/
theorem IsRightDerivedFunctor.inverts {V : Set (C.obj _⦋1⦌)} {loc : C ⟶ L} {G : C ⟶ D}
    {RG : L ⟶ D} {θ : Δ[1] ⊗ C.obj ⟶ D.obj} (hR : IsRightDerivedFunctor V loc G RG θ) :
    QCat.Inverts V loc := by
  have hloc := hR.1
  exact ((hloc L).2.2 loc).1 ⟨𝟙 L, ⟨Bicategory.rightUnitor loc⟩⟩

/-- A degenerate example: when the target is the point `Δ⁰` and `γ` is the identity of `C`, viewed
as the localisation at `W = ∅`, any `RF` together with any `α` is a right derived functor.
Catalogue: ht-def-derived-functor-3. -/
theorem isRightDerivedFunctor_point (K : QCat.{u}) (G RG : K ⟶ QCat.point.{u})
    (θ : Δ[1] ⊗ K.obj ⟶ (QCat.point.{u}).obj) :
    IsRightDerivedFunctor (∅ : Set (K.obj _⦋1⦌)) (𝟙 K) G RG θ := by
  have hpt : IsTerminal (QCat.point.{u}).obj := stdSimplex.isTerminalObj₀
  have hFun : IsTerminal (sHom K.obj (QCat.point.{u}).obj) := hpt.isTerminalObj (ihom K.obj) _
  have hComma := isTerminalComma (curry (fst K.obj Δ[0] ≫ G.hom) : Δ[0] ⟶ sHom K.obj _)
    (eHomWhiskerRight SSet (𝟙 K : K ⟶ K).hom (QCat.point.{u}).obj)
    stdSimplex.isTerminalObj₀ hFun hFun
  refine ⟨isLocalization_id_of_isIso _ ?_, K.property, K.property, (QCat.point.{u}).property,
    yonedaEquiv (hComma.from Δ[0]), ?_, ?_, isHomInitial_of_isTerminal hComma _⟩
  · intro a b d hd
    simp only [Set.mem_empty_iff_false] at hd
  · exact (hFun.isTerminalObj (ihom Δ[1]) _).hom_ext _ _
  · exact hFun.hom_ext _ _

/-- The case `γ = 𝟙` of Lemma 7.5.24 (localising at `W = ∅`) with target the nerve of a preorder:
`F`, equipped with its identity transformation, is a right derived functor of itself. In other
words `(F, id)` is an initial vertex of the coslice `F ↓ Fun(C, N(P))`, so the initiality clause is
really tested here.
Catalogue: ht-def-derived-functor-3. -/
theorem isRightDerivedFunctor_id_nerve (Q : Type u) [Preorder Q]
    (K : QCat.{u}) (G : K ⟶ (⟨nerve Q, inferInstance⟩ : QCat.{u})) :
    IsRightDerivedFunctor (∅ : Set (K.obj _⦋1⦌)) (𝟙 K) G G
      (snd _ _ ≫ G.hom) := by
  let TG := thinFun K.obj Q
  let a : Δ[0] ⟶ sHom K.obj (nerve Q) := curry (fst K.obj Δ[0] ≫ G.hom)
  let r := eHomWhiskerRight SSet (𝟙 K : K ⟶ K).hom (nerve Q)
  have hr : r = 𝟙 _ := eHomWhiskerRight_id (V := SSet) K.obj (nerve Q)
  have hr' (y : (sHom K.obj (nerve Q)) _⦋0⦌) : r.app _ y = y := by rw [hr]; rfl
  let I : Δ[0] ⟶ sHom Δ[1] (sHom K.obj (nerve Q)) := curry <| curry <|
    lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ snd _ _ ≫ G.hom
  let v₀ := commaVertex a r TG (I.app _ pt) pt (a.app _ pt)
    ((expIhom K.obj (nerve Q)).ext₀ (thinNerve Q).sep fun c => by
      refine (ev_ev_curry _ _ c).trans ?_
      exact (ev_curry_fst G.hom c).symm)
    ((expIhom K.obj (nerve Q)).ext₀ (thinNerve Q).sep fun c => by
      refine (ev_ev_curry _ _ c).trans ?_
      rw [hr']
      exact (ev_curry_fst G.hom c).symm)
  refine ⟨isLocalization_id_of_isIso _ fun _ _ _ hd => (Set.notMem_empty _ hd).elim,
    K.property, K.property, (inferInstance : Quasicategory (nerve Q)), v₀, ?_, ?_, ?_⟩
  · refine (yonedaEquiv_symm_comp' _ _).trans ?_
    exact (congrArg yonedaEquiv.symm (pullbackVertex_fst _ _ _)).trans (yonedaEquiv_symm_app_pt I)
  · refine (yonedaEquiv_symm_comp' _ _).trans ?_
    exact (congrArg (fun z => yonedaEquiv.symm (z : (Δ[0] ⊗ sHom K.obj (nerve Q)) _⦋0⦌).2)
      (pullbackVertex_snd _ _ _)).trans (yonedaEquiv_symm_app_pt a)
  · refine isHomInitial_comma a r thinPoint TG TG v₀ fun w => ⟨trivial, ?_⟩
    have hw := (expSHom Δ[1] _).rel_ev TG ((comma.toArrow a r).app _ w) (yonedaEquiv (𝟙 Δ[1]))
    rw [vtx_ι, vtx_ι, (comma_ev a r w).1, (comma_ev a r w).2, hr',
      eq_pt ((comma.toProd a r).app _ w).1] at hw
    have hv₀ : ((comma.toProd a r).app _ v₀).2 = a.app _ pt :=
      congrArg (fun z : (Δ[0] ⊗ sHom K.obj (nerve Q)) _⦋0⦌ => z.2) (pullbackVertex_snd _ _ _)
    rw [hv₀]
    exact hw

/-- A non-example in which initiality is the only clause to break. Take `𝟙` of the point, which
localises at `∅`, and the target `N(Fin 2)`: the vertex `1` together with the edge `0 ⟶ 1` is not a
right derived functor of the vertex `0`. The comma does have the vertex `(1, 0 ⟶ 1)`, but
`Map((1, 0 ⟶ 1), (0, id))` is empty, so that vertex is not initial.
Catalogue: ht-def-derived-functor-3. -/
theorem not_isRightDerivedFunctor_nerve_one : ¬ IsRightDerivedFunctor
    (∅ : Set ((QCat.point.{0}).obj _⦋1⦌)) (𝟙 _)
    (QCat.pointAt
      (A := (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})) (nerveEquiv.symm 0))
    (QCat.pointAt
      (A := (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})) (nerveEquiv.symm 1))
    (fst _ _ ≫
      edgeMap (thinNerve (Fin 2)) thinNerve_zero_one) := by
  rintro ⟨-, -, -, -, z₁, -, e₁, hinit⟩
  obtain ⟨-, -, -, -, z₀, -, e₀, -⟩ := isRightDerivedFunctor_id_nerve (Fin 2)
    QCat.point.{0} (QCat.pointAt (A := (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0}))
      (nerveEquiv.symm 0))
  obtain ⟨m⟩ := nonempty_of_contractible (hinit z₀)
  have hle : (thinNerve (Fin 2)).R
      ((expIhom Δ[0] (nerve (Fin 2))).ev pt ((comma.toProd _ _).app _ z₁).2)
      ((expIhom Δ[0] (nerve (Fin 2))).ev pt ((comma.toProd _ _).app _ z₀).2) :=
    (Thin.rel_of_homSpace
      (thinComma _ _ thinPoint (thinFun Δ[0] (Fin 2)) (thinFun Δ[0] (Fin 2))) m).2.2 pt
  rw [toProd_app_of_eq z₁ e₁, toProd_app_of_eq z₀ e₀] at hle
  erw [ev_curry_fst, ev_curry_fst] at hle
  change nerveEquiv (C := Fin 2) ((const (X := Δ[0]) (Y := nerve (Fin 2))
      (nerveEquiv.symm 1)).app _ pt) ≤ nerveEquiv (C := Fin 2) ((const (X := Δ[0])
      (Y := nerve (Fin 2)) (nerveEquiv.symm 0)).app _ pt) at hle
  erw [const_app_zero, const_app_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  exact absurd hle (by decide)

/-- For a left derived functor, the counit `α` starts at `LF ∘ γ` (over the vertex `0` of `Δ¹`)
and ends at `F`.
Catalogue: ht-def-derived-functor-2. -/
theorem IsLeftDerivedFunctor.counit {V : Set (C.obj _⦋1⦌)} {loc : C ⟶ L} {G : C ⟶ D}
    {LG : L ⟶ D} {θ : Δ[1] ⊗ C.obj ⟶ D.obj} (hL : IsLeftDerivedFunctor V loc G LG θ) :
    stdSimplex.δ 0 ▷ C.obj ≫ θ = snd _ _ ≫ G.hom ∧
      stdSimplex.δ 1 ▷ C.obj ≫ θ = snd _ _ ≫ loc.hom ≫ LG.hom := by
  obtain ⟨-, -, -, -, z, harr, hobj, -⟩ := hL
  obtain ⟨src, tgt⟩ := comma_condition (yonedaEquiv.symm z)
  have hpt : yonedaEquiv.symm z ≫ comma.toProd _ _ ≫ snd _ _ = 𝟙 _ := by
    apply stdSimplex.isTerminalObj₀.hom_ext
  -- the source of the arrow
  rw [reassoc_of% harr, evVertex, toEHomStdSimplexZero_eq] at src
  erw [curry_eHomWhiskerRight] at src
  rw [reassoc_of% hobj] at src
  erw [curry_eHomWhiskerRight_assoc] at src
  erw [comp_curry_snd] at src
  -- the target of the arrow
  rw [reassoc_of% harr, evVertex, toEHomStdSimplexZero_eq] at tgt
  erw [curry_eHomWhiskerRight] at tgt
  rw [reassoc_of% hpt] at tgt
  erw [comp_curry_snd] at tgt
  -- uncurry both equations
  replace src := congrArg (fun k => uncurry (uncurry k)) src
  replace tgt := congrArg (fun k => uncurry (uncurry k)) tgt
  simp only [uncurry_curry, uncurry_natural_left] at src tgt
  rw [← stdSimplex.δ_one_eq_const] at src
  rw [← stdSimplex.δ_zero_eq_const] at tgt
  have key := lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= tgt
  constructor
  · exact key.trans (restrict_snd' G.hom)
  · simpa only [restrict_snd_F, restrict_unit] using
      lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= src

/-- If some left derived functor along `γ` exists, then `γ` inverts `W`.
Catalogue: ht-def-derived-functor-2. -/
theorem IsLeftDerivedFunctor.inverts {V : Set (C.obj _⦋1⦌)} {loc : C ⟶ L} {G : C ⟶ D}
    {LG : L ⟶ D} {θ : Δ[1] ⊗ C.obj ⟶ D.obj} (hL : IsLeftDerivedFunctor V loc G LG θ) :
    QCat.Inverts V loc := by
  have key := (hL.1 L).2.2 loc
  exact key.1 ⟨𝟙 L, ⟨Bicategory.rightUnitor loc⟩⟩

/-- A degenerate example: when the target is the point `Δ⁰` and `γ` is the identity of `C` (which
localises at `W = ∅`), any `LF` with any `α` is a left derived functor.
Catalogue: ht-def-derived-functor-2. -/
theorem isLeftDerivedFunctor_point (K : QCat.{u}) (G LG : K ⟶ QCat.point.{u})
    (θ : Δ[1] ⊗ K.obj ⟶ (QCat.point.{u}).obj) :
    IsLeftDerivedFunctor (∅ : Set (K.obj _⦋1⦌)) (𝟙 K) G LG θ := by
  have hpt : IsTerminal (QCat.point.{u}).obj := stdSimplex.isTerminalObj₀
  have hFun : IsTerminal (sHom K.obj (QCat.point.{u}).obj) := hpt.isTerminalObj (ihom K.obj) _
  have hComma := isTerminalComma
    (eHomWhiskerRight SSet (𝟙 K : K ⟶ K).hom (QCat.point.{u}).obj)
    (curry (fst K.obj Δ[0] ≫ G.hom) : Δ[0] ⟶ sHom K.obj _) hFun stdSimplex.isTerminalObj₀ hFun
  refine ⟨isLocalization_id_of_isIso _ fun _ _ _ hd => (Set.notMem_empty _ hd).elim,
    K.property, K.property, (QCat.point.{u}).property,
    yonedaEquiv (hComma.from Δ[0]), ?_, ?_, ?_⟩
  · exact (hFun.isTerminalObj (ihom Δ[1]) _).hom_ext _ _
  · exact hFun.hom_ext _ _
  · exact isHomTerminal_of_isTerminal hComma _

/-- The dual case `γ = 𝟙` of Lemma 7.5.24: in the slice `Fun(C, N(P)) ↓ F` the vertex `(F, id)` is
terminal, which makes `F` a left derived functor of itself. Here the terminality clause is tested.
Catalogue: ht-def-derived-functor-2. -/
theorem isLeftDerivedFunctor_id_nerve (Q : Type u) [Preorder Q]
    (K : QCat.{u}) (G : K ⟶ (⟨nerve Q, inferInstance⟩ : QCat.{u})) :
    IsLeftDerivedFunctor (∅ : Set (K.obj _⦋1⦌)) (𝟙 K) G G
      (snd _ _ ≫ G.hom) := by
  let TG := thinFun K.obj Q
  let a : Δ[0] ⟶ sHom K.obj (nerve Q) := curry (fst K.obj Δ[0] ≫ G.hom)
  let r := eHomWhiskerRight SSet (𝟙 K : K ⟶ K).hom (nerve Q)
  have hr : r = 𝟙 _ := eHomWhiskerRight_id (V := SSet) K.obj (nerve Q)
  have hr' (y : (sHom K.obj (nerve Q)) _⦋0⦌) : r.app _ y = y := by rw [hr]; rfl
  let I : Δ[0] ⟶ sHom Δ[1] (sHom K.obj (nerve Q)) := curry <| curry <|
    lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ snd _ _ ≫ G.hom
  let v₀ := commaVertex r a TG (I.app _ pt) (a.app _ pt) pt
    ((expIhom K.obj (nerve Q)).ext₀ (thinNerve Q).sep fun c => by
      refine (ev_ev_curry _ _ c).trans ?_
      rw [hr']
      exact (ev_curry_fst G.hom c).symm)
    ((expIhom K.obj (nerve Q)).ext₀ (thinNerve Q).sep fun c => by
      refine (ev_ev_curry _ _ c).trans ?_
      exact (ev_curry_fst G.hom c).symm)
  refine ⟨isLocalization_id_of_isIso _ fun _ _ _ hd => (Set.notMem_empty _ hd).elim,
    K.property, K.property, (inferInstance : Quasicategory (nerve Q)), v₀, ?_, ?_, ?_⟩
  · refine (yonedaEquiv_symm_comp' _ _).trans ?_
    exact (congrArg yonedaEquiv.symm (pullbackVertex_fst _ _ _)).trans (yonedaEquiv_symm_app_pt I)
  · refine (yonedaEquiv_symm_comp' _ _).trans ?_
    exact (congrArg (fun z => yonedaEquiv.symm (z : (sHom K.obj (nerve Q) ⊗ Δ[0]) _⦋0⦌).1)
      (pullbackVertex_snd _ _ _)).trans (yonedaEquiv_symm_app_pt a)
  · refine isHomTerminal_comma r a TG thinPoint TG v₀ fun w => ⟨?_, trivial⟩
    have hw := (expSHom Δ[1] _).rel_ev TG ((comma.toArrow r a).app _ w) (yonedaEquiv (𝟙 Δ[1]))
    rw [vtx_ι, vtx_ι, (comma_ev r a w).1, (comma_ev r a w).2, hr',
      eq_pt ((comma.toProd r a).app _ w).2] at hw
    have hv₀ : ((comma.toProd r a).app _ v₀).1 = a.app _ pt :=
      congrArg (fun z : (sHom K.obj (nerve Q) ⊗ Δ[0]) _⦋0⦌ => z.1) (pullbackVertex_snd _ _ _)
    rw [hv₀]
    exact hw

/-- A non-example in which terminality is the only clause to break. Along `𝟙` of the point and with
target `N(Fin 2)`, the vertex `0` together with the edge `0 ⟶ 1` is not a left derived functor of
the vertex `1`: the comma has the vertex `(0, 0 ⟶ 1)`, but `Map((1, id), (0, 0 ⟶ 1))` is empty, so
that vertex is not terminal.
Catalogue: ht-def-derived-functor-2. -/
theorem not_isLeftDerivedFunctor_nerve_zero : ¬ IsLeftDerivedFunctor
    (∅ : Set ((QCat.point.{0}).obj _⦋1⦌)) (𝟙 _)
    (QCat.pointAt
      (A := (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})) (nerveEquiv.symm 1))
    (QCat.pointAt
      (A := (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})) (nerveEquiv.symm 0))
    (fst _ _ ≫
      edgeMap (thinNerve (Fin 2)) thinNerve_zero_one) := by
  rintro ⟨-, -, -, -, z₀, -, e₀, hterm⟩
  obtain ⟨-, -, -, -, z₁, -, e₁, -⟩ := isLeftDerivedFunctor_id_nerve (Fin 2)
    QCat.point.{0} (QCat.pointAt (A := (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0}))
      (nerveEquiv.symm 1))
  obtain ⟨m⟩ := nonempty_of_contractible (hterm z₁)
  have hle : (thinNerve (Fin 2)).R
      ((expIhom Δ[0] (nerve (Fin 2))).ev pt ((comma.toProd _ _).app _ z₁).1)
      ((expIhom Δ[0] (nerve (Fin 2))).ev pt ((comma.toProd _ _).app _ z₀).1) :=
    (Thin.rel_of_homSpace
      (thinComma _ _ (thinFun Δ[0] (Fin 2)) thinPoint (thinFun Δ[0] (Fin 2))) m).2.1 pt
  rw [toProd_app_of_eq' z₀ e₀, toProd_app_of_eq' z₁ e₁] at hle
  erw [ev_curry_fst, ev_curry_fst] at hle
  change nerveEquiv (C := Fin 2) ((const (X := Δ[0]) (Y := nerve (Fin 2))
      (nerveEquiv.symm 1)).app _ pt) ≤ nerveEquiv (C := Fin 2) ((const (X := Δ[0])
      (Y := nerve (Fin 2)) (nerveEquiv.symm 0)).app _ pt) at hle
  erw [const_app_zero, const_app_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  exact absurd hle (by decide)

namespace FibrationData

/-- Consistency check (7.5.26): suppose `δ = 𝟙` and the weak equivalences of `D` are exactly its
invertible maps. Then `RF` is the right derived functor of `F` precisely when it is one in the sense
of §7.5.23 and `F` turns weak equivalences between fibrant objects into invertible maps.
Catalogue: ht-def-derived-functor. -/
theorem isRightDerivedFunctor_id_iff (Φ : FibrationData C.obj) (loc : C ⟶ L)
    (G : C ⟶ D) (RG : L ⟶ D) (θ : Δ[1] ⊗ C.obj ⟶ D.obj) :
    Φ.IsRightDerivedFunctor (invertibleEdges D) loc (𝟙 D) G RG θ ↔
      (∀ ⦃a b : C.obj _⦋0⦌⦄ (d : Edge a b), Φ.IsFibrant a → Φ.IsFibrant b →
        d.edge ∈ Φ.weakEquivalences → G.hom.app _ d.edge ∈ invertibleEdges D) ∧
        SSet.IsRightDerivedFunctor Φ.weakEquivalences loc G RG θ := by
  have hcomp : (ObjectProperty.homMk (G.hom ≫ (𝟙 D : D ⟶ D).hom) : C ⟶ D) = G :=
    ObjectProperty.hom_ext _ (Category.comp_id G.hom)
  refine ⟨?_, ?_⟩
  · rintro ⟨hG, -, hR⟩
    refine ⟨hG, ?_⟩
    rw [hcomp] at hR
    exact hR
  · rintro ⟨hG, hR⟩
    refine ⟨hG, isLocalization_id_of_isIso _ fun _ _ g hg => hg g rfl, ?_⟩
    rw [hcomp]
    exact hR

/-- A non-example: let the identity edge of the point be a weak equivalence between fibrant objects
and put `W_D = ∅`. The identity functor then fails to carry weak equivalences into `W_D`, hence has
no right derived functor. This is so even though `δ = 𝟙` is a localisation at `∅` and, in the weaker
sense of §7.5.23, every `RF` into the point is a right derived functor.
Catalogue: ht-def-derived-functor. -/
theorem not_isRightDerivedFunctor_point (RG : QCat.point.{u} ⟶ QCat.point.{u})
    (θ : Δ[1] ⊗ (QCat.point.{u}).obj ⟶ (QCat.point.{u}).obj) :
    ¬ pointData.IsRightDerivedFunctor (∅ : Set ((QCat.point.{u}).obj _⦋1⦌))
      (𝟙 _) (𝟙 _) (𝟙 _) RG θ := by
  intro hR
  have hfib : pointData.{u}.IsFibrant pointData.final := ⟨Edge.id _, Set.mem_univ _⟩
  have hbad := hR.1 (Edge.id pointData.final) hfib hfib (Set.mem_univ _)
  exact Set.notMem_empty _ hbad

/-- The unit of the right derived functor starts at `δ ∘ F` (over the vertex `0` of `Δ¹`) and ends
at `RF ∘ γ`.
Catalogue: ht-def-derived-functor. -/
theorem IsRightDerivedFunctor.unit {M : QCat.{u}} {Φ : FibrationData C.obj}
    {V : Set (D.obj _⦋1⦌)} {loc : C ⟶ L} {loc' : D ⟶ M} {G : C ⟶ D} {RG : L ⟶ M}
    {θ : Δ[1] ⊗ C.obj ⟶ M.obj} (hR : Φ.IsRightDerivedFunctor V loc loc' G RG θ) :
    stdSimplex.δ 1 ▷ C.obj ≫ θ = snd _ _ ≫ G.hom ≫ loc'.hom ∧
      stdSimplex.δ 0 ▷ C.obj ≫ θ = snd _ _ ≫ loc.hom ≫ RG.hom := by
  obtain ⟨-, -, hder⟩ := hR
  exact SSet.IsRightDerivedFunctor.unit hder

end FibrationData

end SSet
