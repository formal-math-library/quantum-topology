/-
The faces along which the five pieces of a closed-up 3-manifold meet.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Bordism.TwoVGlueAssoc

/-!
# The faces of a closed-up 3-manifold

The five pieces of the closed-up 3-manifold of a bordism `X` between the surfaces of `f` and `g`
meet along eight faces: each of the two bounding 3-manifolds meets the two cylinders and `X`, and
each cylinder meets a side of `X`.  Maps of the five pieces which agree on these faces are one
map of the closed-up 3-manifold.

## Main results

* `BordismB.CSig.IsClosedUpBordism.faces`: the eight faces.
* `BordismB.CSig.IsClosedUpBordism.exists_map`: a map out of the closed-up 3-manifold.
* `BordismB.CSig.IsClosedUpBordism.eq_cases`: the pieces cover.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

/-- Two functions which agree where two injective maps covering `α` meet are one function on
`α`. -/
theorem exists_map_of_cover {α β γ δ : Type*} {f : β → α} {g : γ → α} (hf : Injective f)
    (hg : Injective g) (hfg : range f ∪ range g = univ) {u : β → δ} {v : γ → δ}
    (huv : ∀ b c, f b = g c → u b = v c) :
    ∃ w : α → δ, (∀ b, w (f b) = u b) ∧ ∀ c, w (g c) = v c := by
  classical
  have hmem : ∀ a, ∃ d, (∀ b, f b = a → u b = d) ∧ ∀ c, g c = a → v c = d := fun a => by
    rcases (hfg.symm ▸ mem_univ a : a ∈ range f ∪ range g) with ⟨b, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨u b, fun b' hb' => by rw [hf hb'], fun c hc => (huv b c hc.symm).symm⟩
    · exact ⟨v c, fun b hb => huv b c hb, fun c' hc' => by rw [hg hc']⟩
  choose w hwf hwg using hmem
  exact ⟨w, fun b => (hwf _ b rfl).symm, fun c => (hwg _ c rfl).symm⟩

end BordismPresentation.Signature

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

variable {A B : Obj} {f g : Hom A B} {X : TwoBordism f.bordism g.bordism}
  {C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : f.bounding.carrier → C.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier}
  {iX : X.carrier → C.carrier}
  {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
  {iT : g.bounding.carrier → C.carrier}

/-- The eight faces along which five maps of the pieces of a closed-up 3-manifold are to agree:
the source face, the target face and the two sides. -/
def FacesAgree {Y : Type*} (φS : f.bounding.carrier → Y)
    (φI : (TwoBordism.cylinder A.bounding).carrier → Y) (φX : X.carrier → Y)
    (φO : (TwoBordism.cylinder B.bounding.reverse).carrier → Y)
    (φT : g.bounding.carrier → Y) : Prop :=
  ((∀ p, φS (f.boundaryIncl (f.inclIn p)) = φI (0, p)) ∧
    (∀ p, φS (f.boundaryIncl (f.inclBordism p)) = φX (X.sourceCollar (halfLineMk 0, p))) ∧
    ∀ p, φS (f.boundaryIncl (f.inclOut p)) = φO (0, p)) ∧
  ((∀ p, φT (g.boundaryIncl (g.inclIn p)) = φI (1, p)) ∧
    (∀ p, φT (g.boundaryIncl (g.inclBordism p)) = φX (X.targetCollar (halfLineMk 0, p))) ∧
    ∀ p, φT (g.boundaryIncl (g.inclOut p)) = φO (1, p)) ∧
  (∀ (u : Icc (0 : ℝ) 1) (y : A.manifold.carrier),
    φI (u, A.bounding.outEnd y) =
      φX (X.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (u, y)))) ∧
  ∀ (u : Icc (0 : ℝ) 1) (y : B.manifold.carrier),
    φX (X.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (u, y))) =
      φO (u, B.bounding.outEnd y)

/-- The start of the collar of the end `{0} × Y` of a cylinder. -/
theorem cylinderInCollar_zero {Y : Type} (p : Y) :
    cylinderInCollar Y (halfLineMk 0, p) = ((0 : Icc (0 : ℝ) 1), p) :=
  Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff (X := Y) _).2
    (halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The start of the collar of the end `{1} × Y` of a cylinder. -/
theorem cylinderOutCollar_zero {Y : Type} (p : Y) :
    cylinderOutCollar Y (halfLineMk 0, p) = ((1 : Icc (0 : ℝ) 1), p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff (X := Y) _).2
    (halfLineCoord_mk_of_nonneg le_rfl))) rfl

namespace IsClosedUpBordism

/-- **The eight faces** along which the five pieces of a closed-up 3-manifold meet. -/
theorem faces (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    FacesAgree (X := X) iS iIn iX iOut iT := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨-, -, hPs, -, ⟨εo, hεo, hPo⟩, ⟨εp, hεp, hPS⟩, ⟨εp', hεp', hPT⟩⟩,
    ⟨-, -, hQs, -, -, ⟨εq, hεq, hQS⟩, ⟨εq', hεq', hQT⟩⟩,
    ⟨hcI, hcS, hdI, hdS⟩, ⟨hRs, -, ⟨εr, hεr, hRT⟩, -⟩, hn, rfl, rfl, rfl, rfl⟩ := hC
  have hS : ∀ z, n (l₁ (f.boundaryIncl z)) = n (l₂ (Q.sourceCollar (halfLineMk 0, z))) := fun z =>
    congrArg n ((hRs.2.2.1.2 _ _).2 ⟨z, rfl, rfl⟩)
  have hT : ∀ z, iT (g.boundaryIncl z) = n (l₂ (Q.targetCollar (halfLineMk 0, z))) := fun z =>
    ((hn.2.2.1.2 _ _).2 ⟨z, rfl, rfl⟩).symm.trans
      (congrArg n (hRT _ (halfLineMk_zero_lt hεr z)).symm)
  have hq : ∀ p, Q.sourceCollar (halfLineMk 0, c p) = k₁ (P.sourceCollar (halfLineMk 0, p)) :=
    fun p => ((hQS _ (halfLineMk_zero_lt hεq p)).1 p).symm
  have hq' : ∀ p, Q.targetCollar (halfLineMk 0, d p) = k₁ (P.targetCollar (halfLineMk 0, p)) :=
    fun p => ((hQT _ (halfLineMk_zero_lt hεq' p)).1 p).symm
  refine ⟨⟨fun p => (hS _).trans (congrArg (n ∘ l₂) ?_),
      fun p => (hS _).trans (congrArg (n ∘ l₂) ?_),
      fun p => (hS _).trans (congrArg (n ∘ l₂) ?_)⟩,
    ⟨fun p => (hT _).trans (congrArg (n ∘ l₂) ?_),
      fun p => (hT _).trans (congrArg (n ∘ l₂) ?_),
      fun p => (hT _).trans (congrArg (n ∘ l₂) ?_)⟩,
    fun u y => congrArg (n ∘ l₂) (congrArg k₁ ?_), fun u y => congrArg (n ∘ l₂) ?_⟩
  · rw [← congrFun hcI p, comp_apply, hq, ← (hPS _ (halfLineMk_zero_lt hεp p)).1 p]
    exact congrArg (k₁ ∘ j₁) (cylinderInCollar_zero p)
  · rw [← congrFun hcS p, comp_apply, hq, ← (hPS _ (halfLineMk_zero_lt hεp p)).2 p]
    rfl
  · rw [← (hQS _ (halfLineMk_zero_lt hεq p)).2 p]
    exact congrArg k₂ (cylinderInCollar_zero p)
  · rw [← congrFun hdI p, comp_apply, hq', ← (hPT _ (halfLineMk_zero_lt hεp' p)).1 p]
    exact congrArg (k₁ ∘ j₁) (cylinderOutCollar_zero p)
  · rw [← congrFun hdS p, comp_apply, hq', ← (hPT _ (halfLineMk_zero_lt hεp' p)).2 p]
    rfl
  · rw [← (hQT _ (halfLineMk_zero_lt hεq' p)).2 p]
    exact congrArg k₂ (cylinderOutCollar_zero p)
  · refine Eq.trans (congrArg j₁ ?_)
      ((hPs.2.2.1.2 _ _).2 ⟨(cylinderDiffeomorph A.manifold).symm (u, y), rfl, rfl⟩)
    show _ = sideCollar A.bounding.outCollar
      (halfLineMk 0, cylinderDiffeomorph A.manifold ((cylinderDiffeomorph A.manifold).symm (u, y)))
    rw [Diffeomorph.apply_symm_apply]
    rfl
  · refine Eq.trans (congrArg k₁ (hPo (_, _) (halfLineMk_zero_lt hεo _)))
      (((hQs.2.2.1.2 _ _).2
        ⟨(cylinderDiffeomorph B.manifold).symm (u, y), rfl, rfl⟩).trans (congrArg k₂ ?_))
    show sideCollar B.bounding.reverse.inCollar
      (halfLineMk 0, cylinderDiffeomorph B.manifold ((cylinderDiffeomorph B.manifold).symm (u, y)))
        = _
    rw [Diffeomorph.apply_symm_apply]
    rfl

/-- The five pieces cover the closed-up 3-manifold. -/
theorem eq_cases (hC : IsClosedUpBordism X C iS iIn iX iOut iT) (z : C.carrier) :
    z ∈ range iS ∨ z ∈ range iIn ∨ z ∈ range iX ∨ z ∈ range iOut ∨ z ∈ range iT := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨-, -, hPs, -⟩, ⟨-, -, hQs, -⟩, -, ⟨hRs, -⟩, hn, rfl, rfl, rfl, rfl⟩ := hC
  rcases (hn.2.2.1.1.symm ▸ mem_univ z : z ∈ range n ∪ range iT) with ⟨r, rfl⟩ | h
  · rcases (hRs.2.2.1.1.symm ▸ mem_univ r : r ∈ range l₁ ∪ range l₂) with ⟨s, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨s, rfl⟩
    · rcases (hQs.2.2.1.1.symm ▸ mem_univ q : q ∈ range k₁ ∪ range k₂) with ⟨p, rfl⟩ | ⟨o, rfl⟩
      · rcases (hPs.2.2.1.1.symm ▸ mem_univ p : p ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact Or.inr (Or.inl ⟨w, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **Maps out of a closed-up 3-manifold.**  Five maps of the pieces which agree on the eight
faces are one map. -/
theorem exists_map (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {Y : Type*}
    {φS : f.bounding.carrier → Y} {φI : (TwoBordism.cylinder A.bounding).carrier → Y}
    {φX : X.carrier → Y} {φO : (TwoBordism.cylinder B.bounding.reverse).carrier → Y}
    {φT : g.bounding.carrier → Y} (hφ : FacesAgree (X := X) φS φI φX φO φT) :
    ∃ φ : C.carrier → Y, (∀ p, φ (iS p) = φS p) ∧ (∀ p, φ (iIn p) = φI p) ∧
      (∀ p, φ (iX p) = φX p) ∧ (∀ p, φ (iOut p) = φO p) ∧ ∀ p, φ (iT p) = φT p := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨hG, hG', hPs, -, ⟨εo, hεo, hPo⟩, ⟨εp, hεp, hPS⟩, ⟨εp', hεp', hPT⟩⟩,
    ⟨hcQ, hdQ, hQs, -, -, ⟨εq, hεq, hQS⟩, ⟨εq', hεq', hQT⟩⟩,
    ⟨hcI, hcS, hdI, hdS⟩, ⟨hRs, -, ⟨εr, hεr, hRT⟩, -⟩, hn, rfl, rfl, rfl, rfl⟩ := hC
  obtain ⟨⟨hS₁, hS₂, hS₃⟩, ⟨hT₁, hT₂, hT₃⟩, hin, hout⟩ := hφ
  obtain ⟨φP, hP₁, hP₂⟩ := BordismPresentation.Signature.exists_map_of_cover hPs.2.1.1 hPs.2.1.2
    hPs.2.2.1.1 (u := φI) (v := φX) fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hPs.2.2.1.2 a b).1 hab
      obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph A.manifold).symm.surjective y
      refine Eq.trans (congrArg φI ?_) (hin u x)
      show sideCollar A.bounding.outCollar
        (_, cylinderDiffeomorph A.manifold ((cylinderDiffeomorph A.manifold).symm (u, x))) = _
      rw [Diffeomorph.apply_symm_apply]
      rfl
  obtain ⟨φQ, hQ₁, hQ₂⟩ := BordismPresentation.Signature.exists_map_of_cover hQs.2.1.1 hQs.2.1.2
    hQs.2.2.1.1 (u := φP) (v := φO) fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hQs.2.2.1.2 a b).1 hab
      obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph B.manifold).symm.surjective y
      rw [← hPo (_, _) (halfLineMk_zero_lt hεo _), hP₂]
      refine (hout u x).trans (congrArg φO ?_)
      show _ = sideCollar B.bounding.reverse.inCollar
        (_, cylinderDiffeomorph B.manifold ((cylinderDiffeomorph B.manifold).symm (u, x)))
      rw [Diffeomorph.apply_symm_apply]
      rfl
  obtain ⟨φR, hR₁, hR₂⟩ := BordismPresentation.Signature.exists_map_of_cover hRs.2.1.1 hRs.2.1.2
    hRs.2.2.1.1 (u := φS) (v := φQ) fun a b hab => by
      obtain ⟨z, rfl, rfl⟩ := (hRs.2.2.1.2 a b).1 hab
      change φS (f.boundaryIncl z) = _
      rcases hcQ.exists_eq z with ⟨q, rfl⟩ | ⟨o, rfl⟩
      · rw [← (hQS _ (halfLineMk_zero_lt hεq q)).1 q, hQ₁]
        rcases hG.exists_eq q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [show c (a₁ p) = f.inclIn p from congrFun hcI p,
            ← (hPS _ (halfLineMk_zero_lt hεp p)).1 p, hP₁]
          exact (hS₁ p).trans (congrArg φI (cylinderInCollar_zero p).symm)
        · rw [show c (a₂ p) = f.inclBordism p from congrFun hcS p,
            ← (hPS _ (halfLineMk_zero_lt hεp p)).2 p, hP₂]
          exact hS₂ p
      · rw [← (hQS _ (halfLineMk_zero_lt hεq o)).2 o, hQ₂]
        exact (hS₃ o).trans (congrArg φO (cylinderInCollar_zero o).symm)
  obtain ⟨φ, h₁, h₂⟩ := BordismPresentation.Signature.exists_map_of_cover hn.2.1.1 hn.2.1.2
    hn.2.2.1.1 (u := φR) (v := φT) fun a b hab => by
      obtain ⟨z, rfl, rfl⟩ := (hn.2.2.1.2 a b).1 hab
      rw [← hRT _ (halfLineMk_zero_lt hεr z), hR₂]
      change _ = φT (g.boundaryIncl z)
      rcases hdQ.exists_eq z with ⟨q, rfl⟩ | ⟨o, rfl⟩
      · rw [← (hQT _ (halfLineMk_zero_lt hεq' q)).1 q, hQ₁]
        rcases hG'.exists_eq q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [show d (b₁ p) = g.inclIn p from congrFun hdI p,
            ← (hPT _ (halfLineMk_zero_lt hεp' p)).1 p, hP₁]
          exact ((hT₁ p).trans (congrArg φI (cylinderOutCollar_zero p).symm)).symm
        · rw [show d (b₂ p) = g.inclBordism p from congrFun hdS p,
            ← (hPT _ (halfLineMk_zero_lt hεp' p)).2 p, hP₂]
          exact (hT₂ p).symm
      · rw [← (hQT _ (halfLineMk_zero_lt hεq' o)).2 o, hQ₂]
        exact ((hT₃ o).trans (congrArg φO (cylinderOutCollar_zero o).symm)).symm
  exact ⟨φ, fun p => (h₁ _).trans (hR₁ p),
    fun p => (((h₁ _).trans (hR₂ _)).trans (hQ₁ _)).trans (hP₁ p),
    fun p => (((h₁ _).trans (hR₂ _)).trans (hQ₁ _)).trans (hP₂ p),
    fun p => ((h₁ _).trans (hR₂ _)).trans (hQ₂ p), h₂⟩

end IsClosedUpBordism

end BordismB.CSig

end
