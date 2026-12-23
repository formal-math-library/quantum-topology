/-
A functor that is invariant under trades has an anomaly by one scalar.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Kirby.ClosedComponent
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The anomaly of a functor invariant under trades

A separate closed component of a diagram leaves every context.  So a braided monoidal functor on
2-handlebodies with values in a category whose unit has scalar endomorphisms turns a separate
framed unknot into a scalar.  If it is invariant under trades of dotted unknots, the scalars of
the two framings are inverse, and along front boundary equivalences the functor changes by the power
of one scalar given by the shift of the signature.

## Main results

* `Kirby.exists_signatureAnomaly`: the anomaly.
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Kirby

open HandlebodyCat KirbyDiagram KirbyTangleCat

/-- A closed diagram beside a diagram gives the product of their morphisms. -/
theorem ofDiagram_tensor_closed {g h : ℕ} (D : KirbyDiagram (2 * g) (2 * h))
    (u : KirbyDiagram 0 0) :
    ofDiagram (g := g) (h := h) (D.tensor u) =
      tensorMor (ofDiagram D) (ofDiagram (g := 0) (h := 0) u) := by
  refine HandlebodyCat.hom_ext ?_
  change idClass g ≫ homMk (D.tensor u) ≫ idClass h =
    pairsTensor (idClass g ≫ homMk D ≫ idClass h) (idClass 0 ≫ homMk u ≫ idClass 0)
  rw [pairsTensor, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, tensorHom_homMk]
  congr 1
  · exact (homMk_sound (TwoDeformation.tensor_zero _)).symm
  congr 1
  exact (homMk_sound (TwoDeformation.tensor_zero _)).symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (J : HandlebodyCat ⥤ C) [J.Braided]

/-- A closed handlebody acts on a morphism by the scalar of its value. -/
theorem exists_smul_map_tensorMor (hEnd : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C))
    (U : (HandlebodyCat.mk 0) ⟶ ⟨0⟩) :
    ∃ c : k, ∀ {X Y : HandlebodyCat} (W : X ⟶ Y), J.map (tensorMor W U) = c • J.map W := by
  obtain ⟨c, hc⟩ := hEnd (ε J ≫ J.map U ≫ η J)
  have hU : J.map U = c • J.map (𝟙 (𝟙_ HandlebodyCat)) := by
    have h := congrArg (fun f => η J ≫ f ≫ ε J) hc
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.η_ε_assoc, Functor.Monoidal.η_ε] at h
    rw [J.map_id]
    exact (Category.comp_id _).symm.trans h
  refine ⟨c, fun {X Y} W => ?_⟩
  have hW : W ⊗ₘ 𝟙 (𝟙_ HandlebodyCat) = W :=
    HandlebodyCat.hom_ext (pairsTensor_idClass_zero (tangle W))
  calc J.map (W ⊗ₘ U) = c • J.map (W ⊗ₘ 𝟙 (𝟙_ HandlebodyCat)) := by
        rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, hU]
        simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul, Category.assoc]
        rfl
    _ = _ := congrArg (c • ·) (congrArg J.map hW)

/-- **The anomaly.**  A braided monoidal functor invariant under trades inside every context
changes by powers of one nonzero scalar along front boundary equivalences, the exponent being the
shift of the signature, provided that the unit has scalar endomorphisms and that two unknots of
opposite framings are deleted by deformations and one trade. -/
theorem exists_signatureAnomaly (hEnd : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C))
    (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (htrade : ∀ (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)),
      J.map (ofDiagram (T.fill (ring n))) = J.map (ofDiagram (T.fill (meridianCircle n))))
    (hpair : ∃ (n : ℕ) (P : Context n n 0 0),
      TwoDeformation ((framedUnknot true).tensor (framedUnknot false))
        (P.fill (meridianCircle n)) ∧ TwoDeformation (P.fill (ring n)) (KirbyDiagram.id 0)) :
    ∃ δ : k, δ ≠ 0 ∧ ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y), boundaryRel W W' →
      J.map W = δ ^ (signature W - signature W') • J.map W' := by
  choose u hu using fun p =>
    exists_smul_map_tensorMor J hEnd (ofDiagram (g := 0) (h := 0) (framedUnknot p))
  have hdef : ∀ {g h : ℕ} {D E : KirbyDiagram (2 * g) (2 * h)}, TwoDeformation D E →
      J.map (ofDiagram D) = J.map (ofDiagram E) := fun h => by
    refine congrArg J.map (HandlebodyCat.hom_ext ?_)
    exact congrArg (fun t => idClass _ ≫ t ≫ idClass _) (homMk_sound h)
  have hblow : ∀ p {g h : ℕ} (T : Context 0 0 (2 * g) (2 * h)),
      J.map (ofDiagram (T.fill (framedUnknot p))) =
        u p • J.map (ofDiagram (T.fill (KirbyDiagram.id 0))) := fun p g h T => by
    have e := hdef (Quotient.exact (T.homMk_fill_closed (framedUnknot p)))
    rw [e, ofDiagram_tensor_closed]
    exact hu p _
  have hone : J.map (ofDiagram (g := 0) (h := 0) (KirbyDiagram.id 0)) = 𝟙 _ := by
    rw [← J.map_id]
    refine congrArg J.map (HandlebodyCat.hom_ext ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  have huu : u true * u false = 1 := by
    obtain ⟨n, P, h, h'⟩ := hpair
    have e₁ := hblow true (g := 0) (h := 0)
      (Context.tensorRight Context.hole (framedUnknot false))
    have e₂ := hblow false (g := 0) (h := 0)
      (Context.tensorLeft (KirbyDiagram.id 0) Context.hole)
    simp only [Context.fill] at e₁ e₂
    rw [e₂, hdef (g := 0) (h := 0) h, ← htrade n (g := 0) (h := 0) P, hdef (g := 0) (h := 0) h',
      hdef (g := 0) (h := 0) (TwoDeformation.tensor_zero (KirbyDiagram.id 0)), smul_smul,
      hone] at e₁
    by_contra hne
    refine h1 ?_
    have e : (u true * u false - 1) • 𝟙 (J.obj ⟨0⟩) = 0 := by
      rw [sub_smul, one_smul, ← e₁, sub_self]
    have e' : 𝟙 (J.obj (HandlebodyCat.mk 0)) = 0 :=
      (smul_eq_zero_iff_right (sub_ne_zero.2 hne)).1 e
    have e'' : 𝟙 (J.obj (𝟙_ HandlebodyCat)) = 0 := e'
    rw [← Functor.Monoidal.ε_η J, ← Category.comp_id (ε J), e'', Limits.comp_zero,
      Limits.zero_comp]
  have h0 : u true ≠ 0 := left_ne_zero_of_mul (huu.trans_ne one_ne_zero)
  have hinv : u false = (u true)⁻¹ := eq_inv_of_mul_eq_one_right huu
  refine ⟨u true, h0, fun {X Y} W W' h => ?_⟩
  suffices main : ∀ {a b : ℕ} {f f' : KirbyDiagram a b}, FrontBoundaryEquiv f f' → ∃ m : ℤ,
      (∀ {A B : ℕ} (T : Context a b A B), (T.fill f').signature = (T.fill f).signature + m) ∧
      ∀ {g h : ℕ} (T : Context a b (2 * g) (2 * h)),
        J.map (ofDiagram (T.fill f')) = u true ^ m • J.map (ofDiagram (T.fill f)) by
    obtain ⟨D, hD⟩ := homMk_surjective (tangle W)
    obtain ⟨D', hD'⟩ := homMk_surjective (tangle W')
    rw [boundaryRel, ← hD, ← hD'] at h
    obtain ⟨m, hm, hJ⟩ := main ((frontBoundaryRel_homMk D D').1 h).symm
    have hV : ∀ (V : X ⟶ Y) (E : KirbyDiagram (2 * X.genus) (2 * Y.genus)),
        homMk E = tangle V → ofDiagram E = V := fun V E hE => HandlebodyCat.hom_ext (by
      change idClass _ ≫ homMk E ≫ idClass _ = _
      rw [hE, tangle_comp_idClass, idClass_comp_tangle])
    have e := hJ (g := X.genus) (h := Y.genus) Context.hole
    simp only [Context.fill, hV W D hD, hV W' D' hD'] at e
    have hs : D.signature = D'.signature + m := hm Context.hole
    rw [signature_ofTangle hD.symm, signature_ofTangle hD'.symm, hs, add_sub_cancel_left]
    exact e
  intro a b f f' hff
  induction hff with
  | deformation h =>
    exact ⟨0, fun T => by rw [(T.fill_deformation h).signature_eq, add_zero],
      fun T => by rw [zpow_zero, one_smul]; exact (hdef (T.fill_deformation h)).symm⟩
  | symm _ ih =>
    obtain ⟨m, hm, hJ⟩ := ih
    exact ⟨-m, fun T => by rw [hm T]; ring,
      fun T => by rw [hJ T, smul_smul, ← zpow_add₀ h0, neg_add_cancel, zpow_zero, one_smul]⟩
  | trans _ _ ih ih' =>
    obtain ⟨m, hm, hJ⟩ := ih
    obtain ⟨m', hm', hJ'⟩ := ih'
    exact ⟨m + m', fun T => by rw [hm' T, hm T]; ring,
      fun T => by rw [hJ' T, hJ T, smul_smul, ← zpow_add₀ h0, add_comm m']⟩
  | @comp_congr a b c f f' g g' _ _ ih ih' =>
    obtain ⟨m, hm, hJ⟩ := ih
    obtain ⟨m', hm', hJ'⟩ := ih'
    refine ⟨m + m', fun T => ?_, fun T => ?_⟩
    · have h₁ := hm (T.trans (.compAbove .hole g))
      have h₂ := hm' (T.trans (.compBelow f' .hole))
      simp only [Context.fill_trans, Context.fill] at h₁ h₂
      rw [h₂, h₁]
      ring
    · have h₁ := hJ (T.trans (.compAbove .hole g))
      have h₂ := hJ' (T.trans (.compBelow f' .hole))
      simp only [Context.fill_trans, Context.fill] at h₁ h₂
      rw [h₂, h₁, smul_smul, ← zpow_add₀ h0, add_comm m']
  | @tensor_congr a b c d f f' g g' _ _ ih ih' =>
    obtain ⟨m, hm, hJ⟩ := ih
    obtain ⟨m', hm', hJ'⟩ := ih'
    refine ⟨m + m', fun T => ?_, fun T => ?_⟩
    · have h₁ := hm (T.trans (.tensorRight .hole g))
      have h₂ := hm' (T.trans (.tensorLeft f' .hole))
      simp only [Context.fill_trans, Context.fill] at h₁ h₂
      rw [h₂, h₁]
      ring
    · have h₁ := hJ (T.trans (.tensorRight .hole g))
      have h₂ := hJ' (T.trans (.tensorLeft f' .hole))
      simp only [Context.fill_trans, Context.fill] at h₁ h₂
      rw [h₂, h₁, smul_smul, ← zpow_add₀ h0, add_comm m']
  | trade n =>
    exact ⟨0, fun T => by rw [signature_fill_trade T, add_zero],
      fun T => by rw [zpow_zero, one_smul]; exact (htrade n T).symm⟩
  | blowUp p =>
    refine ⟨-(if p then 1 else -1), fun T => by rw [signature_fill_framedUnknot T p]; ring,
      fun T => ?_⟩
    rw [hblow p T, smul_smul]
    cases p
    · simp [hinv, h0]
    · simp [h0]

end Kirby
