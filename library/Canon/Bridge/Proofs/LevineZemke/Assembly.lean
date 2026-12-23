/-
The reversed concordance as a left inverse on Khovanov homology, given the pull-back.
-/
import Canon.BarNatan.GradedHomology.Proofs.Theorem
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AllReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AssemblyOne
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Bridge.Proofs.LevineZemke.Homology
import Canon.Bridge.Proofs.LevineZemke.Pullback
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# A left inverse on Khovanov homology, given the pull-back

A cobordism between links is carried to the frames of chosen diagrams by their tracks.  When the
carried cobordism pulls the constant polynomial back to one and has Euler characteristic zero, the
movies that present the cobordism and its reverse have values of bidegree `(0, 0)` that compose to
the identity of disoriented homology, and so to a sign times the identity of Khovanov homology.

## Main definitions

* `ClarkMorrisonWalker.DiagramChoice.carried`: the carried cobordism.

## Main results

* `ClarkMorrisonWalker.exists_movieValues_comp_eq_id`: the values;
* `ClarkMorrisonWalker.leftInverse_of_hasPullback`: the bidegree, the sign and the values.
-/

noncomputable section

open CategoryTheory
open scoped Manifold TensorProduct
open BarNatan (OrientedTangleDiagram Movie khovanovTQFT GradedModuleCatB)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI)
open AlgebraicTopology (eulerCharacteristic)

attribute [local instance] Mat_.linear

namespace Knot.LinkCobordism

/-- A link cobordism and its reverse have the same Euler characteristic. -/
theorem eulerCharacteristic_reverse {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} (S : LinkCobordism L₀ L₁) :
    eulerCharacteristic S.reverse.surface = eulerCharacteristic S.surface :=
  (AlgebraicTopology.eulerCharacteristic_congr
    ((timeFlip.image S.surface).trans (Homeomorph.setCongr (reverse_surface S).symm))).symm

end Knot.LinkCobordism

namespace ClarkMorrisonWalker

open Knot.LinkCobordism

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}

/-- The cobordism carried to the links of the frames of chosen diagrams by their tracks. -/
abbrev DiagramChoice.carried (D : DiagramChoice L) (D' : DiagramChoice L')
    (C : Knot.LinkCobordism L L') : Knot.LinkCobordism D.frame.link D'.frame.link :=
  D.track.reverse.stack (C.stack D'.track)

/-- After the track of a chosen diagram, the class of a cobordism in the slab determines it. -/
theorem DiagramChoice.isIsotopicRelBoundary (D : DiagramChoice L)
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
    {T T' : Knot.LinkCobordism D.frame.link M}
    (h : D.track.toCollared.toHom ≫ T.toCollared.toHom =
      D.track.toCollared.toHom ≫ T'.toCollared.toHom) :
    T.toSlab.IsIsotopicRelBoundary T'.toSlab := by
  have : IsIso D.track.toCollared.toHom :=
    Canon.LinkCobordism.IsTrack.isIso_toHom D.track_isTrack.isTrack_toSlab
  exact Canon.LinkCobordism.IsIsotopicRelCollars.isIsotopicRelBoundary
    (Quotient.exact ((cancel_epi D.track.toCollared.toHom).1 h))

/-- The track of a chosen diagram followed by itself backwards is the product, in the slab. -/
theorem DiagramChoice.track_comp_reverse (D : DiagramChoice L) :
    D.track.toCollared.toHom ≫ D.track.reverse.toCollared.toHom = 𝟙 _ :=
  (toHom_toCollared_stack D.track D.track.reverse).symm.trans
    ((toHom_toCollared_eq D.track_isTrack.isotopicB_stack_reverse).symm.trans
      (Knot.LinkCob.toPeriodOne.map_id ⟨n, L⟩))

/-- The cobordism presented between chosen diagrams is the carried one. -/
theorem isIsotopicRelBoundary_carried {D : DiagramChoice L} {D' : DiagramChoice L'}
    {C : Knot.LinkCobordism L L'} {T : Knot.LinkCobordism D.frame.link D'.frame.link}
    (h : (D.track.stack T).IsotopicB (C.stack D'.track)) :
    T.toSlab.IsIsotopicRelBoundary (D.carried D' C).toSlab := by
  refine D.isIsotopicRelBoundary ?_
  rw [← toHom_toCollared_stack, toHom_toCollared_eq h, toHom_toCollared_stack D.track.reverse,
    ← Category.assoc, D.track_comp_reverse, Category.id_comp]

/-- The cobordism presented for the reverse is the reverse of the carried one. -/
theorem isIsotopicRelBoundary_reverse_carried {D : DiagramChoice L} {D' : DiagramChoice L'}
    {C : Knot.LinkCobordism L L'} {T : Knot.LinkCobordism D'.frame.link D.frame.link}
    (h : (D'.track.stack T).IsotopicB (C.reverse.stack D.track)) :
    T.toSlab.IsIsotopicRelBoundary (D.carried D' C).reverse.toSlab := by
  refine D'.isIsotopicRelBoundary ?_
  have e := (toHom_toCollared_eq (isotopic_reverse_stack D.track.reverse (C.stack D'.track))).trans
    (toHom_toCollared_stack (C.stack D'.track).reverse D.track.reverse.reverse)
  rw [toHom_toCollared_eq (isotopic_reverse_stack C D'.track), reverse_reverse,
    toHom_toCollared_stack] at e
  rw [← toHom_toCollared_stack, toHom_toCollared_eq h, toHom_toCollared_stack, e,
    Category.assoc, ← Category.assoc, D'.track_comp_reverse, Category.id_comp]

/-- The maps of a presenting movie have the read disoriented value of its cobordism as value. -/
theorem isMovieValue_readClass {X Y : OrientedTangleDiagram []} {m : Movie X Y}
    {F : Knot.Frame X.toCode} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {G : Knot.Frame Y.toCode} {S : Knot.LinkCobordism F.link G.link}
    (hm : m.toKnot.Represents F J G S) {Φ : codeClass X ⟶ codeClass Y}
    (hΦ : S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ) :
    IsMovieValue m
      (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) Φ) := by
  obtain ⟨hex, hclass⟩ := (stepValues_of_hasStepReading
    (hasStepReading_of_thirdMove hasMoveStepReading_r3)).movie m F J G S hm
  refine ⟨hex, fun φ hφ => ?_⟩
  obtain ⟨Φ', hΦ', e⟩ := hclass φ hφ
  exact e.trans (congrArg (Diagram.PD.readClass (ω := gaussianI)) (hΦ'.eq hΦ))

/-- A movie has at most one value. -/
theorem IsMovieValue.unique {X Y : OrientedTangleDiagram []} {m : Movie X Y}
    {Φ Φ' : recordClass X ⟶ recordClass Y} (h : IsMovieValue m Φ) (h' : IsMovieValue m Φ') :
    Φ = Φ' :=
  let ⟨φ, hφ⟩ := h.1
  (h.2 φ hφ).symm.trans (h'.2 φ hφ)

/-- Two maps whose base changes are inverse to each other up to signs compose to the product of
the signs times the identity. -/
theorem comp_eq_zsmul_of_baseChange {V W : ModuleCat.{0} ℤ} (f : V →ₗ[ℤ] W) (g : W →ₗ[ℤ] V) (ε ε' : ℤˣ)
    (h : ∀ x, (ε' : ℤ) • g.baseChange GaussianInt ((ε : ℤ) • f.baseChange GaussianInt x) = x)
    (a : V) : g (f a) = ((ε * ε' : ℤˣ) : ℤ) • a := by
  have e := congrArg (fun y => TensorProduct.lid ℤ V
    ((({ toFun := fun z : GaussianInt => z.re
         map_add' := fun _ _ => rfl
         map_smul' := fun k z => by simp } : GaussianInt →ₗ[ℤ] ℤ)).rTensor V y)) (h (1 ⊗ₜ a))
  simp only [map_zsmul, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.coe_mk, AddHom.coe_mk, Zsqrtd.re_one, smul_smul] at e
  erw [one_smul, one_smul] at e
  calc g (f a) = ((ε * ε' : ℤˣ) : ℤ) • ((ε' : ℤ) * (ε : ℤ)) • g (f a) := by
        rw [smul_smul, Units.val_mul, mul_comm (ε' : ℤ), ← Units.val_mul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_smul]
    _ = _ := by rw [e]

variable {κ : ∀ D : Canon.DrawnDiagram,
  FormalComparison (plainFunctor GaussianInt gaussianUnitI) D.drawing.isPlanar_ofLinkDiagram}
  {D : DiagramChoice L} {D' : DiagramChoice L'} {C : Knot.LinkCobordism L L'}
  {g : SaddleGraph (Fin D.frame.n) (Fin D'.frame.n)}
  {m : Movie D.diagram D'.diagram} {m' : Movie D'.diagram D.diagram}

/-- **The values of the two movies compose to the identity of disoriented homology** when the
carried cobordism pulls the constant polynomial back to one. -/
theorem exists_movieValues_comp_eq_id
    (hpull : Knot.HasPullback κ D.frame D'.frame (D.carried D' C) g) (hone : g.pullback 1 = 1)
    (hm : IsPresentedBy D D' C m) (hm' : IsPresentedBy D' D C.reverse m') :
    ∃ (Φ : recordClass D.diagram ⟶ recordClass D'.diagram)
      (Φ' : recordClass D'.diagram ⟶ recordClass D.diagram),
      IsMovieValue m Φ ∧ IsMovieValue m' Φ' ∧
        ∀ r, (khHomologyFunctor GaussianInt gaussianI r).map Φ ≫
          (khHomologyFunctor GaussianInt gaussianI r).map Φ' = 𝟙 _ := by
  obtain ⟨φ, φ', c, c', hv, hv', heq⟩ := hpull
  obtain ⟨J, S, -, hS, hiso⟩ := hm
  obtain ⟨J', S', -, hS', hiso'⟩ := hm'
  have hΦ := isMovieValue_readClass hS (hv.of_isotopic (isIsotopicRelBoundary_carried hiso))
  have hΦ' := isMovieValue_readClass hS'
    (hv'.of_isotopic (isIsotopicRelBoundary_reverse_carried hiso'))
  refine ⟨_, _, hΦ, hΦ', fun r => khHomologyFunctor_map_comp_eq_id (F := D.frame) (G := D'.frame)
    (κ D.frame.drawnDiagram) (κ D'.frame.drawnDiagram) φ φ' c c' ?_ r⟩
  have h := heq 1
  erw [hone, map_one, map_one] at h
  exact h

/-- **A cobordism that pulls the constant polynomial back to one, of Euler characteristic zero,
has its reverse as left inverse on Khovanov homology**: up to one sign over the integers, with
sign one on disoriented homology, whose maps are those over the integers up to sign, and both maps
have bidegree `(0, 0)`. -/
theorem leftInverse_of_hasPullback
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (hκ : ∀ D : Canon.DrawnDiagram,
      (∀ B, (κ D).IsColouredAt (Canon.LinkHomology.windingColour D) B) ∧
        (κ D).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram D.diagram).orientedLayer.1
          (Canon.LinkHomology.windingCycle D).colour)
    (hpull : Knot.HasPullback κ D.frame D'.frame (D.carried D' C) g) (hone : g.pullback 1 = 1)
    (hχ : eulerCharacteristic (D.carried D' C).surface = 0)
    (hm : IsPresentedBy D D' C m) (hm' : IsPresentedBy D' D C.reverse m') :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
    let P := khHomologyFunctor GaussianInt gaussianI
    (∀ i j : ℤ,
      (BarNatan.khovanovHomologyPart D.diagram Fin.instLinearOrder (so D.diagram) i j).map
          (Kh m i).hom ≤
        BarNatan.khovanovHomologyPart D'.diagram Fin.instLinearOrder (so D'.diagram) i j ∧
      (BarNatan.khovanovHomologyPart D'.diagram Fin.instLinearOrder (so D'.diagram) i j).map
          (Kh m' i).hom ≤
        BarNatan.khovanovHomologyPart D.diagram Fin.instLinearOrder (so D.diagram) i j) ∧
    ((∀ i : ℤ, Kh m i ≫ Kh m' i = 𝟙 _) ∨ ∀ i : ℤ, Kh m i ≫ Kh m' i = -𝟙 _) ∧
    (∀ i : ℤ, Function.Injective (Kh m i).hom) ∧
    (∃ Φ : recordClass D.diagram ⟶ recordClass D'.diagram, IsMovieValue m Φ) ∧
    (∃ Φ' : recordClass D'.diagram ⟶ recordClass D.diagram, IsMovieValue m' Φ') ∧
    ∀ (Φ : recordClass D.diagram ⟶ recordClass D'.diagram)
      (Φ' : recordClass D'.diagram ⟶ recordClass D.diagram),
      IsMovieValue m Φ → IsMovieValue m' Φ' →
      (∃ ε : ℤˣ, ∀ r x, recordHomologyEquiv so κ D'.diagram D'.frame r (((P r).map Φ).hom x) =
        (ε : ℤ) • ((Kh m r).hom.baseChange GaussianInt)
          (recordHomologyEquiv so κ D.diagram D.frame r x)) ∧
      (∃ ε : ℤˣ, ∀ r x, recordHomologyEquiv so κ D.diagram D.frame r (((P r).map Φ').hom x) =
        (ε : ℤ) • ((Kh m' r).hom.baseChange GaussianInt)
          (recordHomologyEquiv so κ D'.diagram D'.frame r x)) ∧
      ∀ r, (P r).map Φ ≫ (P r).map Φ' = 𝟙 _ := by
  intro Kh P
  obtain ⟨Φ, Φ', hΦ, hΦ', hid⟩ := exists_movieValues_comp_eq_id hpull hone hm hm'
  obtain ⟨J, S, -, hS, hiso⟩ := hm
  obtain ⟨J', S', -, hS', hiso'⟩ := hm'
  let V := stepValues_of_hasStepReading (hasStepReading_of_thirdMove hasMoveStepReading_r3)
  obtain ⟨ε, hε⟩ := exists_sign_recordHomologyEquiv so hκ hS (V.movie m _ J _ S hS).2 hΦ
  obtain ⟨ε', hε'⟩ := exists_sign_recordHomologyEquiv so hκ hS' (V.movie m' _ J' _ S' hS').2 hΦ'
  have hcomp : ∀ (i : ℤ) a, (Kh m' i).hom ((Kh m i).hom a) = ((ε * ε' : ℤˣ) : ℤ) • a :=
    fun i a => comp_eq_zsmul_of_baseChange (Kh m i).hom (Kh m' i).hom ε ε' (fun x => by
      obtain ⟨y, rfl⟩ := (recordHomologyEquiv so κ D.diagram D.frame i).surjective x
      rw [← hε i y, ← hε' i, show ((P i).map Φ').hom (((P i).map Φ).hom y) = y from
        congr($(hid i).hom y)]) a
  refine ⟨fun i j => ?_, ?_, fun i => ?_, ⟨Φ, hΦ⟩, ⟨Φ', hΦ'⟩, fun Ψ Ψ' hΨ hΨ' => ?_⟩
  · have h := (BarNatan.khovanovHomology_functorial_up_to_sign_proved so).1
    have hS0 : eulerCharacteristic S.surface = 0 :=
      ((eulerCharacteristic_toSlab S).symm.trans
        ((Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic D.frame.toDrawing
          D'.frame.toDrawing (isIsotopicRelBoundary_carried hiso)).trans
            (eulerCharacteristic_toSlab _))).trans hχ
    have hS0' : eulerCharacteristic S'.surface = 0 :=
      ((eulerCharacteristic_toSlab S').symm.trans
        ((Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic D'.frame.toDrawing
          D.frame.toDrawing (isIsotopicRelBoundary_reverse_carried hiso')).trans
            (eulerCharacteristic_toSlab _))).trans ((eulerCharacteristic_reverse _).trans hχ)
    have a := (h _ _ _ _ S).1 m J hS i j
    have b := (h _ _ _ _ S').1 m' J' hS' i j
    rw [hS0, add_zero] at a
    rw [hS0', add_zero] at b
    exact ⟨a, b⟩
  · rcases Int.units_eq_one_or (ε * ε') with e | e
    · refine Or.inl fun i => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      exact (hcomp i a).trans (by rw [e, Units.val_one, one_smul]; rfl)
    · refine Or.inr fun i => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      exact (hcomp i a).trans (by rw [e, Units.val_neg, Units.val_one]; exact neg_one_zsmul a)
  · intro a b hab
    have h := congrArg (Kh m' i).hom hab
    rw [hcomp, hcomp] at h
    exact smul_left_cancel (ε * ε') h
  · rw [hΨ.unique hΦ, hΨ'.unique hΦ']
    exact ⟨⟨ε, hε⟩, ⟨ε', hε'⟩, hid⟩

end ClarkMorrisonWalker

end
