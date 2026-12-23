/-
Classes of links of `(F, B)` are classes of framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.Axis
import Canon.Bridge.Proofs.Skein.Marked.GoodParam
import Canon.Bridge.Proofs.Skein.Marked.PushFamilies
import Canon.Bridge.Proofs.Skein.Marked.Reparam
import Canon.Bridge.Proofs.Skein.Marked.ParamChange

/-!
# Classes of links and classes of framed curves

A parametrised link is moved by a small push to one with good bands, whose axis is a system of
framed curves.  The isotopy class of this axis depends only on the isotopy class of the link, and
this gives a map from the isotopy classes of links onto those of framed curves.

## Main definitions and results

* `Skein.MarkedBridge.IsCurveClassOf`: a class of curves is that of the axis of a pushed link.
* `Skein.MarkedBridge.curveClass`, `Skein.MarkedBridge.surjective_curveClass`.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m n' m' : ℕ}

/-- The class `x` of framed curves is that of the axis of a link with good bands which comes from
a parametrisation of `L` by a family with fixed annuli. -/
def IsCurveClassOf (L : MarkedLink (𝓡∂ 2) B) (x : Quot (MarkedCurves.IsStep (F := F) (B := B))) :
    Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ)
    (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
    (hT : IsAxis B c (A 1) loop arc),
    IsSmoothBandDeformation thickeningModel (fun _ => c) A ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B c (A u)) ∧
    L.1 = bandSystemSet c (A 0) ∧ (∀ j, IsGood (A 1 j)) ∧
    x = Quot.mk _ ⟨n, m, loop, arc, hT.1⟩

variable [T2Space F] [CompactSpace F]

/-- **The axes of two good links joined by any family of links are isotopic.** -/
theorem isIsotopic_axis_of_linkFamily (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (A u))
    (h₀ : ∀ j, IsGood (A 0 j)) (h₁ : ∀ j, IsGood (A 1 j))
    {loop loop' : Fin n → ℝ → FramedPoint F} {arc arc' : Fin m → ℝ → FramedPoint F}
    (hT : IsAxis B (C 0) (A 0) loop arc) (hT' : IsAxis B (C 1) (A 1) loop' arc') :
    (⟨n, m, loop, arc, hT.1⟩ : MarkedCurves F B).IsIsotopic ⟨n, m, loop', arc', hT'.1⟩ := by
  obtain ⟨P, hPu, hP1, hPp, hP0, hPg⟩ := exists_pushFamilies hd h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hgood : ∀ δ, ∀ u ∈ Icc (0 : ℝ) 1, (∀ j, IsGood (A u j)) ∨ 0 < δ →
      IsGoodParam B (C u) (P δ u) := fun δ u hu hor =>
    ⟨hPp δ u hu, fun j => hPg δ u hu j (hor.symm.imp_right fun hh => hh j)⟩
  obtain ⟨l₀, a₀, hT₀⟩ := exists_isAxis o (hgood 0 0 i0 (.inl h₀))
  obtain ⟨l₁, a₁, hT₁⟩ := exists_isAxis o (hgood 1 0 i0 (.inr one_pos))
  obtain ⟨l₂, a₂, hT₂⟩ := exists_isAxis o (hgood 1 1 i1 (.inr one_pos))
  obtain ⟨l₃, a₃, hT₃⟩ := exists_isAxis o (hgood 0 1 i1 (.inl h₁))
  have e₁ := isIsotopic_axis_of_bandSystemSet_eq o ⟨h 0 i0, h₀⟩ (hgood 0 0 i0 (.inl h₀))
    (bandSystemSet_congr fun j => (hP0 0 j).symm) hT hT₀
  have e₂ := isIsotopic_axis_of_family o hB (hPu 0) (fun δ _ => hgood δ 0 i0 (.inl h₀)) hT₀ hT₁
  have e₃ := isIsotopic_axis_of_family o hB hP1 (fun u hu => hgood 1 u hu (.inr one_pos)) hT₁ hT₂
  have e₄ := isIsotopic_axis_of_family o hB (hPu 1) (fun δ _ => hgood δ 1 i1 (.inl h₁)) hT₃ hT₂
  have e₅ := isIsotopic_axis_of_bandSystemSet_eq o ⟨h 1 i1, h₁⟩ (hgood 0 1 i1 (.inl h₁))
    (bandSystemSet_congr fun j => (hP0 1 j).symm) hT' hT₃
  exact (((e₁.trans _ _ _ e₂).trans _ _ _ e₃).trans _ _ _ (e₄.symm _ _)).trans _ _ _ (e₅.symm _ _)

/-- Every link has a class of framed curves. -/
theorem exists_isCurveClassOf (o : ManifoldOrientation (𝓡∂ 2) F)
    (L : MarkedLink (𝓡∂ 2) B) : ∃ x, IsCurveClassOf L x := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  obtain ⟨P, hPu, -, hPp, hP0, hPg⟩ :=
    exists_pushFamilies (TangleStack.isSmoothBandDeformation_const hP.1) fun _ _ => hP
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hg : ∀ j, IsGood (P 1 0 j) := fun j => hPg 1 0 i0 j (.inl one_pos)
  obtain ⟨loop, arc, hT⟩ := exists_isAxis o (⟨hPp 1 0 i0, hg⟩ : IsGoodParam B c (P 1 0))
  exact ⟨_, n, m, c, fun δ => P δ 0, loop, arc, hT, hPu 0, fun δ _ => hPp δ 0 i0,
    hL.trans (bandSystemSet_congr fun j => (hP0 0 j).symm), hg, rfl⟩

/-- **The class of framed curves of a link is unique.** -/
theorem isCurveClassOf_unique (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    {L : MarkedLink (𝓡∂ 2) B} {x y : Quot (MarkedCurves.IsStep (F := F) (B := B))}
    (hx : IsCurveClassOf L x) (hy : IsCurveClassOf L y) : x = y := by
  obtain ⟨n, m, c, A, loop, arc, hT, hd, h, hL, hg, rfl⟩ := hx
  obtain ⟨n', m', c', A', loop', arc', hT', hd', h', hL', hg', rfl⟩ := hy
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hc, τ, Λ, hΛ, hΛa⟩ := exists_rectChange (h 0 i0) (h' 0 i0) (hL'.symm.trans hL)
  set A'' : ℝ → Fin m' → ℝ × ℝ → F × ℝ := fun u j => A u (τ j) ∘ Λ j with hA''
  have hchange : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B c' (A'' u) ∧
      bandSystemSet c' (A'' u) = bandSystemSet c (A u) := fun u hu =>
    isMarkedLinkParam_comp_rectChange (h u hu) (h' 0 i0).1.1 hc τ hΛ
  have hg'' : ∀ j, IsGood (A'' 1 j) := fun j =>
    isGood_comp ⟨(h 1 i1).1.2.1 _, (h 1 i1).1.2.2.1 _,
      fun p hp q hq e => ((h 1 i1).1.2.2.2.1 _ _ p hp q hq e).2, (h 1 i1).1.2.2.2.2.1 _⟩
      ((h 1 i1).2.1 _) (hg _) (hΛ j)
  have hd'' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      (fun p : ℝ × ℝ × ℝ => A'' p.1 j p.2) (univ ×ˢ bandRect) := fun j =>
    (hd.2 (τ j)).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, Λ j p.2))
      (contDiffOn_fst.prodMk ((hΛ j).contDiffOn.comp contDiffOn_snd fun p hp => hp.2)).contMDiffOn
      fun p hp => ⟨trivial, (hΛ j).mapsTo hp.2⟩
  obtain ⟨D, hD, hD0, hD1, hDv⟩ :=
    exists_backAndForth hd'' hd'.2 fun j p hp => hΛa j p hp
  have hDp : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B c' (D u) := fun u _ => by
    obtain ⟨v, hv, e | e⟩ := hDv u <;> rw [e]
    exacts [(hchange v hv).1, h' v hv]
  obtain ⟨l₀, a₀, hT₀⟩ :=
    exists_isAxis o (⟨(hchange 1 i1).1, hg''⟩ : IsGoodParam B c' (A'' 1))
  have hT₀' : IsAxis B c' (D 0) l₀ a₀ := hD0.symm ▸ hT₀
  have hT₁' : IsAxis B c' (D 1) loop' arc' := hD1.symm ▸ hT'
  have e₁ := isIsotopic_axis_of_bandSystemSet_eq o ⟨h 1 i1, hg⟩ ⟨(hchange 1 i1).1, hg''⟩
    (hchange 1 i1).2.symm hT hT₀
  have e₂ := isIsotopic_axis_of_linkFamily o hB (C := fun _ => c') ⟨hd'.1, hD⟩ hDp
    (by rw [hD0]; exact hg'') (by rw [hD1]; exact hg') hT₀' hT₁'
  exact Quot.eqvGen_sound (e₁.trans _ _ _ e₂)

/-- **Isotopic links have one class of framed curves.** -/
theorem exists_isCurveClassOf_of_isotopic (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    {L L' : MarkedLink (𝓡∂ 2) B} (hL : L.IsotopicB L') :
    ∃ x, IsCurveClassOf L x ∧ IsCurveClassOf L' x := by
  obtain ⟨n, m, C, A, hd, h, e₀, e₁⟩ := hL
  obtain ⟨P, hPu, hP1, hPp, hP0, hPg⟩ := exists_pushFamilies hd h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hg : ∀ u ∈ Icc (0 : ℝ) 1, IsGoodParam B (C u) (P 1 u) := fun u hu =>
    ⟨hPp 1 u hu, fun j => hPg 1 u hu j (.inl one_pos)⟩
  obtain ⟨l₀, a₀, hT₀⟩ := exists_isAxis o (hg 0 i0)
  obtain ⟨l₁, a₁, hT₁⟩ := exists_isAxis o (hg 1 i1)
  exact ⟨_, ⟨n, m, C 0, fun δ => P δ 0, l₀, a₀, hT₀, hPu 0, fun δ _ => hPp δ 0 i0,
      e₀.trans (bandSystemSet_congr fun j => (hP0 0 j).symm), (hg 0 i0).2, rfl⟩,
    ⟨n, m, C 1, fun δ => P δ 1, l₁, a₁, hT₁, hPu 1, fun δ _ => hPp δ 1 i1,
      e₁.trans (bandSystemSet_congr fun j => (hP0 1 j).symm), (hg 1 i1).2,
      Quot.eqvGen_sound (isIsotopic_axis_of_family o hB hP1 hg hT₀ hT₁)⟩⟩

/-- The class of framed curves of a class of links. -/
def curveClass (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite) :
    MarkedLinkClass (𝓡∂ 2) B → Quot (MarkedCurves.IsStep (F := F) (B := B)) :=
  Quot.lift (fun L => (exists_isCurveClassOf o L).choose) fun L L' h => by
    obtain ⟨x, hx, hx'⟩ := exists_isCurveClassOf_of_isotopic o hB h
    exact (isCurveClassOf_unique o hB (exists_isCurveClassOf o L).choose_spec hx).trans
      (isCurveClassOf_unique o hB (exists_isCurveClassOf o L').choose_spec hx').symm

/-- On a link it is any of its classes. -/
theorem curveClass_mk (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    {L : MarkedLink (𝓡∂ 2) B} {x : Quot (MarkedCurves.IsStep (F := F) (B := B))}
    (h : IsCurveClassOf L x) : curveClass o hB (MarkedLinkClass.mk L) = x :=
  isCurveClassOf_unique o hB (exists_isCurveClassOf o L).choose_spec h

/-- On a link with good bands it is the class of any axis. -/
theorem curveClass_mk_of_isGoodParam (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsGoodParam B c a)
    {L : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet c a)
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hT : IsAxis B c a loop arc) :
    curveClass o hB (MarkedLinkClass.mk L) = Quot.mk _ ⟨n, m, loop, arc, hT.1⟩ :=
  curveClass_mk o hB ⟨n, m, c, fun _ => a, loop, arc, hT,
    TangleStack.isSmoothBandDeformation_const h.1.1, fun _ _ => h.1, hL, h.2, rfl⟩

/-- Every class of framed curves is that of a link. -/
theorem surjective_curveClass (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite) :
    Surjective (curveClass (B := B) o hB) := by
  rintro ⟨T⟩
  obtain ⟨c, a, h, hT, -⟩ := exists_goodParam o hB T
  exact ⟨MarkedLinkClass.mk ⟨bandSystemSet c a, _, _, c, a, h.1, rfl⟩,
    curveClass_mk_of_isGoodParam o hB h rfl hT⟩

end Skein.MarkedBridge
