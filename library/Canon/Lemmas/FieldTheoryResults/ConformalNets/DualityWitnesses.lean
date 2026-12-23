/-
Separable witnesses of the duality of a finite conformal net.
-/
import Canon.Lemmas.ConformalNet.Dual.Zigzag
import Canon.Lemmas.VonNeumann.ConnesFusion.Separable
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SeparableTriangle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorDefectAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Separable witnesses of the duality of a finite conformal net

The two zigzags of the evaluation and the coevaluation of a finite conformal net are witnessed
among finite nets, defects on separable spaces and separable sectors: the threefold product is a
finite net, the two products of defects and their fusion are separable defects, and the fusion has
a separable sector with a separable inverse to the identity defect.

## Main results

* `FieldTheoryResults.ConformalNets.nonempty_zigzagFusion`: over any threefold tensor product the two
  products of defects fuse to the stretched identity defect.
* `FieldTheoryResults.ConformalNets.exists_separable_inverse`: an invertible sector between separable
  defects, with separable inverse and composites.
* `FieldTheoryResults.ConformalNets.exists_zigzag_witnesses`,
  `FieldTheoryResults.ConformalNets.exists_zigzag'_witnesses`: the two zigzags with separable witnesses.
-/

open TopologicalSpace VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

section Zigzag

variable {A T T' P : Net} {τ : Net.TensorProduct A A.reverse T}
  {τ' : Net.TensorProduct A.reverse A T'} {r : BicolouredNet T Net.trivial}
  {s : BicolouredNet Net.trivial T'}

/-- **The zigzag fusion over any threefold product**: for associated products `π` and `π'` on a
net `P`, every `1 ⊗ s` and `r ⊗ 1` over them fuse to the stretched identity defect. -/
theorem nonempty_zigzagFusion (hA : A.IsConformal) (hr : Net.IsEvaluation τ r)
    (hs : Net.IsCoevaluation τ' s) {π : Net.TensorProduct T A P} {π' : Net.TensorProduct A T' P}
    (hτ : τ.IsAssociated τ' π π') {X : BicolouredNet A P} {Y : BicolouredNet P A}
    (φX : BicolouredNet.TensorProduct (TensorUnit.unitRight A) π' (BicolouredNet.identity A) s X)
    (φY : BicolouredNet.TensorProduct π (TensorUnit.unitLeft A) r (BicolouredNet.identity A) Y) :
    Nonempty (BicolouredNet.Fusion X Y (BicolouredNet.identity A).stretched) := by
  obtain ⟨eX, heX, hXl, hXr, hXw, hX₁, hX₂⟩ := hs.exists_iso_zigzag φX
  obtain ⟨eY, heY, hYl, hYr, hYb, hY₁, hY₂⟩ := hr.exists_iso_zigzag φY
  obtain ⟨l, hl₁, hl₂, hl, hlw⟩ := hA.exists_zigzagLeft eX heX hXl hXr hXw
  obtain ⟨m, hm₁, hm₂, hm, hmb⟩ := hA.exists_zigzagRight eY heY hYl hYr hYb
  obtain ⟨S, -⟩ := hA.vacuumSectorLo upperHalf (m := 0) (by norm_num [upperHalf])
    (by norm_num [upperHalf])
  obtain ⟨C, hC⟩ := hA.exists_vacuum S
  have := hA.separable standard.oriented
  have := hA.separable standard.mirrorBlack.oriented
  have := hA.separable standard.mirrorWhite.oriented
  have hid := hC.isVacuum_identitySector hA
  obtain ⟨H, UH, hH⟩ := Sector.exists_tensorProduct φX φX C.identitySector (hs.vacuumSector hA C)
  obtain ⟨K, UK, hK⟩ := Sector.exists_tensorProduct φY φY (hr.vacuumSector hA C) C.identitySector
  obtain ⟨G, ϖ, hϖ⟩ := hC.exists_zigzagRep hA hτ (LinearIsometryEquiv.refl ℂ C.space)
    (LinearIsometryEquiv.refl ℂ C.space)
    (fun J _ _ z y hz v => by
      obtain rfl : z = τ'.first J y := (τ'.bijective J).1 (hz.trans (τ'.iso_first J y).symm)
      exact DFunLike.congr_fun (C.tensorAct_first hA τ' _ _ _ y) v)
    (fun J _ _ z y hz v => by
      obtain rfl : z = τ'.second J y := (τ'.bijective J).1 (hz.trans (τ'.iso_second J y).symm)
      exact DFunLike.congr_fun (C.tensorAct_second hA τ' _ _ _ y) v)
    (fun z => hs.fold _ z) (fun _ _ _ => rfl)
    (fun J _ _ z y hz v => by
      obtain rfl : z = τ.first J y := (τ.bijective J).1 (hz.trans (τ.iso_first J y).symm)
      exact DFunLike.congr_fun (C.tensorAct_first hA τ _ _ _ y) v)
    (fun J _ _ z y hz v => by
      obtain rfl : z = τ.second J y := (τ.bijective J).1 (hz.trans (τ.iso_second J y).symm)
      exact DFunLike.congr_fun (C.tensorAct_second hA τ _ _ _ y) v)
    (fun z => hr.fold _ z) (fun _ _ _ => rfl) hH hK (l standard)
    (fun z x hz => hl₁ _ z x (hX₁ _ z x hz)) (fun z y hz => hl₂ _ z _ (hX₂ _ z y hz))
    (m standard)
    (fun z x hz => hm₁ _ z _ (hY₁ _ z x hz)) (fun z y hz => hm₂ _ z y (hY₂ _ z y hz))
  exact ⟨{
    left := l
    right := m
    left_natural := hl
    right_natural := hm
    left_white := hlw
    right_black := hmb
    generate := fun I => hA.isGeneratedBy_zigzag (eX _) (heX _).2 (eY _) (heY _).2 (l I) (m I)
      (hl₁ I) (hl₂ I) (hm₁ I) (hm₂ I)
    realised := ⟨H, K,
      hH.isVacuum hid (hs.isVacuum_vacuumSector hA C hC)
        (NormalStarAlgHom.id (A.alg standard.oriented).alg) Function.bijective_id
        (hs.fold standard) (hs.fold_bijective _),
      hK.isVacuum (hr.isVacuum_vacuumSector hA C hC) hid (hr.fold standard) (hr.fold_bijective _)
        (NormalStarAlgHom.id (A.alg standard.oriented).alg) Function.bijective_id,
      G, ϖ, hϖ⟩ }⟩

end Zigzag

section Sectors

variable {A B : Net} {D E : BicolouredNet A B}

/-- A sector with an inverse, between defects on separable standard spaces, is separable. -/
theorem separableSpace_of_inverse [SeparableSpace (D.alg standard).space]
    [SeparableSpace (E.alg standard).space] {H : Sector D E} {K : Sector E D} {V : Sector D D}
    {W : Sector E E} (hV : Sector.IsVerticalFusion H K V) (hVv : V.IsVacuum)
    (hW : Sector.IsVerticalFusion K H W) (hWv : W.IsVacuum) : SeparableSpace H.space := by
  obtain ⟨S, R, U, -, -⟩ := hV
  obtain ⟨T, R', U', hl, -⟩ := hW
  have hVs := separableSpace_of_isVacuum hVv
  have : SeparableSpace V.toBimodule.space := hVs
  have : SeparableSpace S.space := StandardForm.separableSpace S
  have : SeparableSpace R.toBimodule.space := U.symm.surjective.denseRange.separableSpace
    U.symm.continuous
  obtain ⟨T', U'', hl', -⟩ := hWv
  refine R.separableSpace_first (R'.left_injective_of_injective fun a b hab => T'.rep_injective ?_)
  refine ContinuousLinearMap.ext fun v => U''.injective ((hl' a v).trans ?_)
  refine Eq.trans ?_ (hl' b v).symm
  obtain ⟨w, hw⟩ := U'.surjective (U'' v)
  rw [← hw, ← hl, ← hl, hab]

end Sectors

variable {a b : FiniteNet} {F G : Defect a b}

/-- An invertible sector between separable defects gives a separable sector with a separable
inverse, both composites being separable vacuum sectors. -/
theorem exists_separable_inverse {H : Sector F.net G.net} (h : H.IsInvertible) :
    ∃ (H : DefectSector F G) (K : DefectSector G F) (V : DefectSector F F)
      (W : DefectSector G G),
      (Sector.IsVerticalFusion H.sector K.sector V.sector ∧ V.sector.IsVacuum) ∧
        Sector.IsVerticalFusion K.sector H.sector W.sector ∧ W.sector.IsVacuum := by
  obtain ⟨K, V, W, ⟨hV, hVv⟩, hW, hWv⟩ := h
  have := F.separable standard
  have := G.separable standard
  exact ⟨⟨H, separableSpace_of_inverse hV hVv hW hWv⟩,
    ⟨K, separableSpace_of_inverse hW hWv hV hVv⟩, ⟨V, separableSpace_of_isVacuum hVv⟩,
    ⟨W, separableSpace_of_isVacuum hWv⟩, ⟨hV, hVv⟩, hW, hWv⟩

/-- **The first zigzag with separable witnesses.** -/
theorem exists_zigzag_witnesses (a : FiniteNet) {T T' : FiniteNet}
    (τ : Net.TensorProduct a.net a.net.reverse T.net)
    (τ' : Net.TensorProduct a.net.reverse a.net T'.net) (r : Defect T FiniteNet.trivial)
    (s : Defect FiniteNet.trivial T') (hr : Net.IsEvaluation τ r.net)
    (hs : Net.IsCoevaluation τ' s.net) :
    ∃ (P : FiniteNet) (ρ : Net.TensorProduct a.net FiniteNet.trivial.net a.net)
      (κ : Net.TensorProduct FiniteNet.trivial.net a.net a.net)
      (π : Net.TensorProduct T.net a.net P.net) (π' : Net.TensorProduct a.net T'.net P.net)
      (X : Defect a P) (Y : Defect P a) (F : Defect a a)
      (_ : BicolouredNet.TensorProduct ρ π' (Defect.identity a).net s.net X.net)
      (_ : BicolouredNet.TensorProduct π κ r.net (Defect.identity a).net Y.net)
      (_ : BicolouredNet.Fusion X.net Y.net F.net),
      (∀ I x, ρ.iso I x = leftFactor _ x) ∧ (∀ I x, κ.iso I x = rightFactor _ x) ∧
        τ.IsAssociated τ' π π' ∧
        ∃ (H : DefectSector F (Defect.identity a)) (K : DefectSector (Defect.identity a) F)
          (V : DefectSector F F) (W : DefectSector (Defect.identity a) (Defect.identity a)),
          (Sector.IsVerticalFusion H.sector K.sector V.sector ∧ V.sector.IsVacuum) ∧
            Sector.IsVerticalFusion K.sector H.sector W.sector ∧ W.sector.IsVacuum := by
  obtain ⟨P, ⟨π⟩⟩ := exists_finiteNet_tensor T a
  obtain ⟨π', hτ⟩ := Net.TensorProduct.exists_isAssociated τ τ' π
  obtain ⟨X, hXα, ⟨φX⟩⟩ := BicolouredNet.exists_tensorProduct_alg (TensorUnit.unitRight a.net) π'
    (Defect.identity a).net s.net
  obtain ⟨Y, hYα, ⟨φY⟩⟩ := BicolouredNet.exists_tensorProduct_alg π (TensorUnit.unitLeft a.net)
    r.net (Defect.identity a).net
  have hXs : ∀ I, SeparableSpace (X.alg I).space := fun I => by
    have := (Defect.identity a).separable I
    have := s.separable I
    rw [hXα]
    exact HilbertTensor.separableSpace
  have hYs : ∀ I, SeparableSpace (Y.alg I).space := fun I => by
    have := (Defect.identity a).separable I
    have := r.separable I
    rw [hYα]
    exact HilbertTensor.separableSpace
  obtain ⟨φ⟩ := nonempty_zigzagFusion a.isConformal hr hs hτ φX φY
  obtain ⟨H, hH⟩ := a.isConformal.exists_isInvertible_stretched
  exact ⟨P, TensorUnit.unitRight a.net, TensorUnit.unitLeft a.net, π, π',
    ⟨X, φX.isDefect (Defect.identity a).isDefect s.isDefect (Defect.identity a).separable
      s.separable, hXs⟩,
    ⟨Y, φY.isDefect r.isDefect (Defect.identity a).isDefect r.separable
      (Defect.identity a).separable, hYs⟩,
    ⟨_, a.isConformal.isDefect_stretched, fun I => a.isConformal.separable _⟩,
    φX, φY, φ, fun _ _ => rfl, fun _ _ => rfl, hτ, exists_separable_inverse hH⟩

/-- **The second zigzag with separable witnesses**: it is the first one of the opposite net, read
backwards. -/
theorem exists_zigzag'_witnesses (a : FiniteNet) {T T' : FiniteNet}
    (τ : Net.TensorProduct a.net a.net.reverse T.net)
    (τ' : Net.TensorProduct a.net.reverse a.net T'.net) (r : Defect T FiniteNet.trivial)
    (s : Defect FiniteNet.trivial T') (hr : Net.IsEvaluation τ r.net)
    (hs : Net.IsCoevaluation τ' s.net) :
    ∃ (P : FiniteNet) (κ : Net.TensorProduct FiniteNet.trivial.net a.net.reverse a.net.reverse)
      (ρ : Net.TensorProduct a.net.reverse FiniteNet.trivial.net a.net.reverse)
      (π : Net.TensorProduct T'.net a.net.reverse P.net)
      (π' : Net.TensorProduct a.net.reverse T.net P.net)
      (X : Defect ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩ P)
      (Y : Defect P ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩)
      (F : Defect ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩
        ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩)
      (_ : BicolouredNet.TensorProduct κ π s.net (BicolouredNet.identity a.net.reverse) X.net)
      (_ : BicolouredNet.TensorProduct π' ρ (BicolouredNet.identity a.net.reverse) r.net Y.net)
      (_ : BicolouredNet.Fusion X.net Y.net F.net),
      (∀ I x, κ.iso I x = rightFactor _ x) ∧ (∀ I x, ρ.iso I x = leftFactor _ x) ∧
        τ'.IsAssociated τ π π' ∧
        ∃ (H : DefectSector F (Defect.identity ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩))
          (K : DefectSector (Defect.identity ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩) F)
          (V : DefectSector F F)
          (W : DefectSector (Defect.identity ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩)
            (Defect.identity ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩)),
          (Sector.IsVerticalFusion H.sector K.sector V.sector ∧ V.sector.IsVacuum) ∧
            Sector.IsVerticalFusion K.sector H.sector W.sector ∧ W.sector.IsVacuum := by
  obtain ⟨τ₁, hl, hrt⟩ := τ.swap.exists_doubleReverse
  obtain ⟨τ₂, hl', hrt'⟩ := τ'.exists_doubleReverse
  obtain ⟨P, ρ, κ, π, π', X, Y, F, tX, tY, φ, hρ, hκ, hass, hR⟩ := exists_zigzag_witnesses
    ⟨a.net.reverse, a.isConformal.reverse, a.isFinite.reverse⟩ τ₁ τ₂.swap r s
    (hr.reverse (fun I z y hz => τ.swap_iso_eq_leftFactor_iff.1 ((hl I z y).1 hz))
      fun I z x hz => τ.swap_iso_eq_rightFactor_iff.1 ((hrt I z x).1 hz))
    (hs.reverse (fun I z x hz => (hrt' I z x).1 (τ₂.swap_iso_eq_leftFactor_iff.1 hz))
      fun I z y hz => (hl' I z y).1 (τ₂.swap_iso_eq_rightFactor_iff.1 hz))
  refine ⟨P, ρ.swap, κ.swap, π'.swap, π.swap, X, Y, F, tX.swap, tY.swap, φ,
    fun I x => ρ.swap_iso_eq_rightFactor_iff.2 (hρ I x),
    fun I x => κ.swap_iso_eq_leftFactor_iff.2 (hκ I x),
    Net.TensorProduct.IsAssociated.of_swap fun I =>
      ⟨fun x c p hc hp => (hass I).1 x c p ((hl I c x).2 hc) hp, ?_, ?_⟩, hR⟩
  · exact fun y c p d hc hp hd => (hass I).2.1 _ c p d ((hrt I c y).2 hc) hp
      (τ₂.swap_iso_eq_leftFactor_iff.2 ((hrt' I d y).2 (τ'.swap_iso_eq_leftFactor_iff.1 hd)))
  · exact fun z p d hp hd => (hass I).2.2 z p d hp
      (τ₂.swap_iso_eq_rightFactor_iff.2 ((hl' I d z).2 (τ'.swap_iso_eq_rightFactor_iff.1 hd)))

end FieldTheoryResults.ConformalNets
