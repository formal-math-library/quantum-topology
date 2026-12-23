/-
The caps of a handle in the double of two round spheres.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs
import Canon.Lemmas.DefectTQFT.FRS.RoundCut

/-!
# Caps in the double of two round spheres

Over two round spheres lie four. The hemispheres of the side `b` of the two spheres over the
sphere `b` form two pairs of caps; forgetting the sphere below maps the four to the two spheres
over a single one.

## Main definitions

* `DefectTQFT.RoundSheets.roundPairs colour coupon h`: the two pairs.
* `DefectTQFT.RoundSheets.roundGlue`: the map to the double of one sphere.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB DGGPR Set DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

universe v u

namespace DefectTQFT.RoundSheets

/-- The upper (`n = 0`) or lower (`n = 1`) of the spheres over one. -/
def layer : Fin 2 → S2 → S2 ⊕ S2
  | 0 => Sum.inl
  | 1 => Sum.inr

/-- The cap `b` of the pair `n`: the radial projection to a sphere over the sphere `b`. -/
def roundCapMap (n : Fin 2) (b : Bool) (p : ℝ × ℝ × ℝ) : (S2 ⊕ S2) ⊕ (S2 ⊕ S2) :=
  compSpheres b (layer n (ofSpace p))

theorem roundCapMap_injective {n n' : Fin 2} {b b' : Bool} {p q : ℝ × ℝ × ℝ}
    (hp : sqLength p = 1) (hq : sqLength q = 1) (h : roundCapMap n b p = roundCapMap n' b' q) :
    n = n' ∧ b = b' ∧ p = q := by
  fin_cases n <;> fin_cases n' <;> cases b <;> cases b' <;>
    simp [roundCapMap, compSpheres, layer] at h ⊢ <;> exact ofSpace_injOn hp hq h

theorem contMDiffAt_roundCapMap (n : Fin 2) (b : Bool) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (roundCapMap n b) p := by
  have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (layer n) := by
    fin_cases n
    · exact ContMDiff.inl
    · exact ContMDiff.inr
  have h2 : ContMDiff (𝓡 2) (𝓡 2) ∞ (compSpheres b) := by
    cases b
    · exact ContMDiff.inr
    · exact ContMDiff.inl
  exact (h2.comp h1 _).comp p (contMDiffAt_ofSpace hp)

theorem mfderiv_roundCapMap (n : Fin 2) (b : Bool) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (roundCapMap n b) p v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v := by
  have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (layer n ∘ ofSpace) p v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v := by
    fin_cases n
    · exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := S2) ofSpace p) v
    · exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := S2) ofSpace p) v
  refine Eq.trans ?_ h1
  cases b
  · exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := S2 ⊕ S2) (layer n ∘ ofSpace) p) v
  · exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := S2 ⊕ S2) (layer n ∘ ofSpace) p) v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l r : Bool × Bool → C}

/-- The colours at the poles of the caps. -/
def handleColour (l r : Bool × Bool → C) : Fin 2 → Bool → C
  | 0, b => l (b, b)
  | 1, b => r (b, b)

/-- The two pairs of caps over the hemispheres of the side `b` of the sphere `b`. -/
def roundPairs (coupon : ∀ n, (handleColour l r n false)ᘁ ⟶ handleColour l r n true) :
    ArcPairs (pairsSurface l r) where
  num := 2
  cap := roundCapMap
  colour := handleColour l r
  coupon := coupon
  contMDiffOn_cap n b := ⟨{p | 0 < sqLength p}, isOpen_sqLength_pos,
    fun p hp => lt_of_lt_of_eq one_pos hp.1.symm,
    fun p hp => (contMDiffAt_roundCapMap n b hp).contMDiffWithinAt⟩
  cap_injective _ _ _ _ _ _ hp hq h := roundCapMap_injective hp.1 hq.1 h
  cap_positive n b p hp v w _ _ h := by
    obtain ⟨hn, β, hβ, ho⟩ :=
      positive_basis_ofSpace (lt_of_lt_of_eq one_pos hp.1.symm) h
    refine ⟨hn, β, fun i => (hβ i).trans ?_, ho.trans ?_⟩
    · exact congrArg (fun f => f (Fin.cast hn i)) (congrArg₂ (fun x y => ![x, y])
        (mfderiv_roundCapMap n b p v).symm (mfderiv_roundCapMap n b p w).symm)
    · fin_cases n <;> cases b <;> rfl
  mark n b := by
    have hp : 0 < sqLength ((0, 0, heightSign b) : ℝ × ℝ × ℝ) := by
      cases b <;> norm_num [sqLength, heightSign]
    have e : polePt b = ofSpace (pole b) := polePt_eq_ofSpace b
    have hv : (poleVec b (0, 1, 0) : EuclideanSpace ℝ (Fin 2)) =
        ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (roundCapMap n b) (pole b) (0, 1, 0) :) := by
      have hs : shifted b (0, 0, heightSign b) = (2 : ℝ) • ((0, 0, heightSign b) : ℝ × ℝ × ℝ) := by
        cases b <;> norm_num [shifted, heightSign]
      have h2 := mfderiv_ofSpace_smul two_pos hp (0, 1, 0)
      rw [← hs] at h2
      have half : ∀ x y z : EuclideanSpace ℝ (Fin 2), x = (2 : ℝ) • y → z = y →
          z = (1 / 2 : ℝ) • x := by
        rintro _ y _ rfl rfl
        rw [smul_smul]
        norm_num
      exact half _ _ _ ((mfderiv_roundCapMap n b (pole b) (0, 1, 0)).trans h2) rfl
    have key : ∀ m : MarkedPoint C (pairsSurface l r).surface, m ∈ (pairsSurface l r).marks →
        ∀ h : m.pt = roundCapMap n b (pole b), m.positive = false →
          m.colour = handleColour l r n b → (m.vec : EuclideanSpace ℝ (Fin 2)) = poleVec b (0, 1, 0) →
        ∃ (m : MarkedPoint C (pairsSurface l r).surface) (h : m.pt = roundCapMap n b (pole b)),
          m ∈ (pairsSurface l r).marks ∧ m.positive = false ∧ m.colour = handleColour l r n b ∧
            ∃ a > (0 : ℝ), (h ▸ m.vec : TangentSpace (𝓡 2) (roundCapMap n b (pole b))) =
              a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (roundCapMap n b) (pole b) (0, 1, 0) := by
      intro m hm h h1 h2 h3
      refine ⟨m, h, hm, h1, h2, 1 / 2, by norm_num, ?_⟩
      obtain ⟨x, s, v, hv0, c⟩ := m
      dsimp only at h
      subst h
      exact h3.trans hv
    have hpv : ((poleMark false (fun c => l (b, c)) b).vec : EuclideanSpace ℝ (Fin 2)) =
        poleVec b (0, 1, 0) := (poleVec_eq b _).symm
    fin_cases n <;> cases b
    · exact key (MarkedPoint.inr (MarkedPoint.inl (poleMark false (fun c => l (false, c)) false)))
        (Or.inr ⟨_, Or.inl ⟨_, ⟨false, rfl⟩, rfl⟩, rfl⟩)
        (congrArg (compSpheres false ∘ Sum.inl) e) rfl rfl hpv
    · exact key (MarkedPoint.inl (MarkedPoint.inl (poleMark false (fun c => l (true, c)) true)))
        (Or.inl ⟨_, Or.inl ⟨_, ⟨true, rfl⟩, rfl⟩, rfl⟩)
        (congrArg (compSpheres true ∘ Sum.inl) e) rfl rfl hpv
    · exact key (MarkedPoint.inr (MarkedPoint.inr (poleMark false (fun c => r (false, c)) false)))
        (Or.inr ⟨_, Or.inr ⟨_, ⟨false, rfl⟩, rfl⟩, rfl⟩)
        (congrArg (compSpheres false ∘ Sum.inr) e) rfl rfl (poleVec_eq false _).symm
    · exact key (MarkedPoint.inl (MarkedPoint.inr (poleMark false (fun c => r (true, c)) true)))
        (Or.inl ⟨_, Or.inr ⟨_, ⟨true, rfl⟩, rfl⟩, rfl⟩)
        (congrArg (compSpheres true ∘ Sum.inr) e) rfl rfl (poleVec_eq true _).symm
  mark_unique n b p hp m hm h := by
    obtain ⟨b', hb'⟩ : ∃ b', polePt b' = ofSpace p := by
      rcases hm with ⟨_, ⟨_, ⟨b', rfl⟩, rfl⟩ | ⟨_, ⟨b', rfl⟩, rfl⟩, rfl⟩ |
        ⟨_, ⟨_, ⟨b', rfl⟩, rfl⟩ | ⟨_, ⟨b', rfl⟩, rfl⟩, rfl⟩ <;> refine ⟨b', ?_⟩ <;>
          fin_cases n <;> cases b <;>
            first
              | exact Sum.inl.inj (Sum.inl.inj h) | exact Sum.inr.inj (Sum.inl.inj h)
              | exact Sum.inl.inj (Sum.inr.inj h) | exact Sum.inr.inj (Sum.inr.inj h)
              | nomatch h
    rw [polePt_eq_ofSpace] at hb'
    have hs : sqLength ((0, 0, heightSign b') : ℝ × ℝ × ℝ) = 1 := by
      cases b' <;> norm_num [sqLength, heightSign]
    obtain rfl := ofSpace_injOn hs hp.1 hb'
    have h2 := hp.2
    cases b <;> cases b' <;> first | rfl | (norm_num [heightSign] at h2)

/-- The map that forgets the sphere below. -/
def roundGlue : (S2 ⊕ S2) ⊕ (S2 ⊕ S2) → S2 ⊕ S2 :=
  Sum.elim id id

theorem roundGlue_compSpheres (b : Bool) (s : S2 ⊕ S2) : roundGlue (compSpheres b s) = s := by
  cases b <;> rfl

/-- The caps of the pair `0` lie on the upper, those of the pair `1` on the lower sheet, over
the mirrored points. -/
theorem incl_layer {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    incl (layer 0 (ofSpace p)) = (spaceMap p, 1) ∧
      incl (layer 1 (ofSpace p)) = (spaceMap (p.1, -p.2.1, p.2.2), -1) :=
  ⟨rfl, Prod.ext (congrArg toSheet (flip_ofSpace hp)) rfl⟩

end DefectTQFT.RoundSheets

end
