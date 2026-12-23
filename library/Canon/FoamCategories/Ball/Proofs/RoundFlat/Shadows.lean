/-
Shadows of flat cobordisms over larger sets and after a change of time.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic

/-!
# Shadows of flat cobordisms

Over a larger set a flat cobordism adds only what rests, so homeomorphisms of shadows and shapes
over a set extend to larger ones.  A change of time that fades out towards the rim gives shadows
that are homeomorphic fixing the rim.

## Main results

* `FloerLinks.EventValues.exists_relHomeomorph_extend`: **a larger set**.
* `FloerLinks.EventValues.exists_relHomeomorph_retime`: **another time**.
* `FloerLinks.EventValues.IsShapedMovie.congr`, `FloerLinks.FlatMap.IsShaped.enlarge`.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace FlatMap

/-- Relative homeomorphisms compose. -/
theorem IsRelHomeomorph.trans {α : Type*} [TopologicalSpace α] {K A B C : Set α} {f g f' g' : α → α}
    (h : IsRelHomeomorph K A B f g) (h' : IsRelHomeomorph K B C f' g') :
    IsRelHomeomorph K A C (f' ∘ f) (g ∘ g') where
  continuousOn := h'.continuousOn.comp h.continuousOn h.mapsTo
  continuousOn' := h.continuousOn'.comp h'.continuousOn' h'.mapsTo'
  mapsTo := h'.mapsTo.comp h.mapsTo
  mapsTo' := h.mapsTo'.comp h'.mapsTo'
  leftInvOn x hx := by simp [h'.leftInvOn (h.mapsTo hx), h.leftInvOn hx]
  rightInvOn x hx := by simp [h.rightInvOn (h'.mapsTo' hx), h'.rightInvOn hx]
  fixes x hx := by
    have hB : x ∈ B := by simpa [h.fixes hx] using h.mapsTo hx.1
    simp [h.fixes hx, h'.fixes ⟨hB, hx.2⟩]
  fixes' x hx := by
    have hB : x ∈ B := by simpa [h'.fixes' hx] using h'.mapsTo' hx.1
    simp [h'.fixes' hx, h.fixes' ⟨hB, hx.2⟩]

variable {N : ℕ} {Z Z₀ R U₀ : Set (ℝ × ℝ)} {T T' : LocalTerm N} {h₀ h₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {S₀ : Set Trace.Space}

/-- **A shape with resting points beside it**: a piece homeomorphic to a shaped one with upright
lines beside it, fixing the rim, has the shape with the lines beside it. -/
theorem IsShaped.enlarge (h : IsShaped h₀ h₁ Z₀ T S₀) (hc : IsCompact T.support)
    (hT : T.support ⊆ U₀ ×ˢ Icc (0 : ℝ) 1) (hS : ∀ x ∈ S₀, x.1 ∈ h₀ '' U₀)
    (hR : IsCompact R) (hRZ : R ⊆ Z₀) (hdisj : Disjoint U₀ Z)
    (heq : EqOn h₀ h₁ Z₀) {f g : Trace.Space → Trace.Space}
    (hf : IsRelHomeomorph (pieceRim Z) T'.support (T.support ∪ R ×ˢ Icc (0 : ℝ) 1) f g) :
    IsShaped h₀ h₁ Z T' (S₀ ∪ (h₀ '' R) ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨a, ha, hai, haS, har, hab⟩ := h
  have hend : ∀ x : Trace.Space, x.1 ∈ Z₀ → endMap h₀ h₁ x = (h₀ x.1, x.2) := fun x hx => by
    unfold endMap
    split_ifs with h1
    exacts [Prod.ext (heq hx).symm h1.symm, rfl]
  let b : Trace.Space → Trace.Space := fun x => if x ∈ T.support then a x else (h₀ x.1, x.2)
  have bT : EqOn b a T.support := fun x hx => if_pos hx
  have bR : EqOn b (fun x => (h₀ x.1, x.2)) (R ×ˢ Icc (0 : ℝ) 1) := fun x hx => by
    by_cases hxT : x ∈ T.support
    · rw [bT hxT, har ⟨hxT, Or.inl (hRZ hx.1)⟩, hend x (hRZ hx.1)]
    · exact if_neg hxT
  have hb : ContinuousOn b (T.support ∪ R ×ˢ Icc (0 : ℝ) 1) :=
    ((ha.congr bT).union_of_isClosed
      ((((h₀.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn).congr bR)
      hc.isClosed (hR.prod isCompact_Icc).isClosed)
  have himg : b '' (T.support ∪ R ×ˢ Icc (0 : ℝ) 1) = S₀ ∪ (h₀ '' R) ×ˢ Icc (0 : ℝ) 1 := by
    rw [image_union, bT.image_eq, haS, bR.image_eq]
    refine congrArg _ (Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨mem_image_of_mem _ hy.1, hy.2⟩,
      fun ⟨⟨q, hq, e⟩, ht⟩ => ⟨(q, x.2), ⟨hq, ht⟩, Prod.ext e rfl⟩⟩)
  have hbi : InjOn b (T.support ∪ R ×ˢ Icc (0 : ℝ) 1) := by
    have cross : ∀ x ∈ T.support, ∀ y ∈ R ×ˢ Icc (0 : ℝ) 1, b x = b y → x = y := by
      intro x hx y hy e
      rw [bT hx, bR hy] at e
      have hxr : x ∈ pieceRim Z₀ := hab x hx (Or.inl ⟨y.1, hRZ hy.1, (congrArg Prod.fst e).symm⟩)
      simp only [har ⟨hx, hxr⟩, ← hend y (hRZ hy.1)] at e
      exact endMap_injective e
    rintro x (hx | hx) y (hy | hy) e
    · rw [bT hx, bT hy] at e
      exact hai hx hy e
    · exact cross x hx y hy e
    · exact (cross y hy x hx e.symm).symm
    · rw [bR hx, bR hy] at e
      exact Prod.ext (h₀.injective (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hfimg : f '' T'.support = T.support ∪ R ×ˢ Icc (0 : ℝ) 1 :=
    subset_antisymm hf.mapsTo.image_subset fun y hy => ⟨g y, hf.mapsTo' hy, hf.rightInvOn hy⟩
  refine ⟨b ∘ f, hb.comp hf.continuousOn hf.mapsTo, hbi.comp hf.leftInvOn.injOn hf.mapsTo,
    by rw [image_comp, hfimg, himg], fun x hx => ?_, fun x hx hr => ?_⟩
  · show b (f x) = _
    have hxA : x ∈ T.support ∪ R ×ˢ Icc (0 : ℝ) 1 := by
      simpa [hf.fixes hx] using hf.mapsTo hx.1
    rw [hf.fixes hx, id_eq]
    rcases hxA with hxT | hxR
    · rw [bT hxT]
      exact har ⟨hxT, hx.2.imp (fun h' => (disjoint_left.1 hdisj (hT hxT).1 h').elim) id⟩
    · rw [bR hxR, hend x (hRZ hxR.1)]
  · have hy : f x ∈ pieceRim Z := by
      rcases hf.mapsTo hx with hyT | hyR
      · change b (f x) ∈ _ at hr
        rw [bT hyT] at hr
        rcases hr with ⟨z, hz, e⟩ | hr
        · obtain ⟨u, hu, e'⟩ := hS _ (haS ▸ mem_image_of_mem a hyT)
          exact (disjoint_left.1 hdisj hu ((h₀.injective (e.trans e'.symm)) ▸ hz)).elim
        · have hyr := hab _ hyT (Or.inr hr)
          rw [har ⟨hyT, hyr⟩, endMap_snd] at hr
          exact Or.inr hr
      · change b (f x) ∈ _ at hr
        rw [bR hyR] at hr
        exact hr.imp (fun ⟨z, hz, e⟩ => h₀.injective e ▸ hz) id
    have := hf.fixes' ⟨hf.mapsTo hx, hy⟩
    rw [hf.leftInvOn hx, id_eq] at this
    exact this ▸ hy

end FlatMap

namespace EventValues

open FlatMap

variable {N : ℕ} {k : Type} [CommRing k] {X Y : DrawnLink} {U V W Z : Set (ℝ × ℝ)} {z₀ : ℝ}
  {S S' : Knot.LinkCobordism X.link Y.link}

/-- A shaped sequence is one of an isotopic cobordism with homeomorphic points. -/
theorem IsShapedMovie.congr (h : IsShapedMovie N k U W X Y S) (hS : S'.IsotopicB S)
    {f g : Trace.Space → Trace.Space}
    (hfg : IsRelHomeomorph (pieceRim (X.chart '' rimPoints X.diagram U)) (flatShadow S W)
      (flatShadow S' W) f g) : IsShapedMovie N k U W X Y S' := by
  obtain ⟨heq, T, d, F, hF, hT, hmov⟩ := h
  exact ⟨heq, T, d, F, hF, hT.congr heq hfg, hmov.of_isotopicB hS⟩

/-- Over the outside two flat cobordisms from one link have the same points. -/
theorem mem_flatShadow_iff_of_notMem (hS : IsFlatOver S V z₀) (hS' : IsFlatOver S' V z₀)
    {x : Trace.Space} (hx : x.1 ∉ V) : x ∈ flatShadow S W ↔ x ∈ flatShadow S' W :=
  and_congr_right fun ht => and_congr_right fun _ => exists_congr fun p =>
    and_congr_right fun hp => (hS.rest _ ht p (hp ▸ hx)).trans (hS'.rest _ ht p (hp ▸ hx)).symm

/-- The shadow over a closed set is closed. -/
theorem isClosed_flatShadow (S : Knot.LinkCobordism X.link Y.link) (hW : IsClosed W) :
    IsClosed (flatShadow S W) := by
  have hproj : Continuous planeProj := by unfold planeProj; fun_prop
  have e : flatShadow S W = (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (planeProj p.1, p.2)) ''
      (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) ∩ W ×ˢ Icc (0 : ℝ) 1 := by
    ext x
    refine ⟨fun ⟨ht, hy, p, hp, hm⟩ => ⟨⟨(p, x.2), ⟨hm, ht⟩, Prod.ext hp rfl⟩, hy, ht⟩, ?_⟩
    rintro ⟨⟨⟨p, t⟩, ⟨hm, -⟩, rfl⟩, hy, ht⟩
    exact ⟨ht, hy, p, rfl, hm⟩
  rw [e]
  exact (S.isCompact'.image ((hproj.comp continuous_fst).prodMk continuous_snd)).isClosed.inter
    (hW.prod isClosed_Icc)

/-- **A homeomorphism of shadows extends to a larger set**, resting beside, where it fixes the
limits of the resting points. -/
theorem exists_relHomeomorph_extend (hV : IsClosed V) (hW : IsClosed W) (hVW : V ⊆ W)
    (hS : IsFlatOver S V z₀) (hS' : IsFlatOver S' V z₀) (hZ : Disjoint Z V)
    {f g : Trace.Space → Trace.Space}
    (hf : IsRelHomeomorph (pieceRim (closure (planeProj '' X.link.carrier \ V)))
      (flatShadow S V) (flatShadow S' V) f g) :
    ∃ f g, IsRelHomeomorph (pieceRim Z) (flatShadow S W) (flatShadow S' W) f g := by
  classical
  set C := closure (planeProj '' X.link.carrier \ V)
  have key : ∀ {S S' : Knot.LinkCobordism X.link Y.link} {f g : Trace.Space → Trace.Space},
      IsFlatOver S V z₀ → IsFlatOver S' V z₀ →
      IsRelHomeomorph (pieceRim C) (flatShadow S V) (flatShadow S' V) f g →
      ContinuousOn (fun x => if x.1 ∈ V then f x else x) (flatShadow S W) ∧
      MapsTo (fun x => if x.1 ∈ V then f x else x) (flatShadow S W) (flatShadow S' W) ∧
      LeftInvOn (fun x => if x.1 ∈ V then g x else x) (fun x => if x.1 ∈ V then f x else x)
        (flatShadow S W) ∧
      EqOn (fun x => if x.1 ∈ V then f x else x) id (flatShadow S W ∩ pieceRim Z) := by
    intro S S' f g hS hS' hf
    have inV : ∀ {x}, x ∈ flatShadow S W → x.1 ∈ V → x ∈ flatShadow S V := fun hx h =>
      ⟨hx.1, h, hx.2.2⟩
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine ((hf.continuousOn.congr fun x hx => if_pos hx.2.1).union_of_isClosed
        ((continuousOn_id (s := flatShadow S W ∩ Prod.fst ⁻¹' C)).congr fun x hx => ?_)
        (isClosed_flatShadow S hV)
        ((isClosed_flatShadow S hW).inter (isClosed_closure.preimage continuous_fst))).mono ?_
      · show (if x.1 ∈ V then f x else x) = x
        split_ifs with h
        exacts [hf.fixes ⟨inV hx.1 h, Or.inl hx.2⟩, rfl]
      · intro x hx
        by_cases h : x.1 ∈ V
        · exact Or.inl (inV hx h)
        · obtain ⟨-, -, p, hp, hm⟩ := id hx
          exact Or.inr ⟨hx, subset_closure ⟨⟨p, (hS.rest _ hx.1 p (hp ▸ h)).1 hm, hp⟩, h⟩⟩
    · show (if x.1 ∈ V then f x else x) ∈ _
      split_ifs with h
      · obtain ⟨a, b, c⟩ := hf.mapsTo (inV hx h)
        exact ⟨a, hVW b, c⟩
      · exact (mem_flatShadow_iff_of_notMem hS hS' h).1 hx
    · show (if (if x.1 ∈ V then f x else x).1 ∈ V then g (if x.1 ∈ V then f x else x)
        else (if x.1 ∈ V then f x else x)) = x
      by_cases h : x.1 ∈ V
      · simp only [if_pos h, if_pos (hf.mapsTo (inV hx h)).2.1]
        exact hf.leftInvOn (inV hx h)
      · simp only [if_neg h]
    · show (if x.1 ∈ V then f x else x) = x
      split_ifs with h
      · exact hf.fixes ⟨inV hx.1 h, hx.2.imp (fun h' => (disjoint_left.1 hZ h' h).elim) id⟩
      · rfl
  obtain ⟨a, b, c, d⟩ := key hS hS' hf
  obtain ⟨a', b', c', d'⟩ := key hS' hS hf.symm
  exact ⟨_, _, a, a', b, b', c, c', d, d'⟩

/-- **A change of time is undone fixing the rim.** -/
theorem exists_relHomeomorph_retime (hV : IsClosed V) (hW : IsCompact W)
    (hVW : V ⊆ interior W) (hS : IsFlatOver S V z₀) (hS' : IsFlatOver S' V z₀)
    (hZ : Disjoint Z (interior W)) {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 0 1))
    (hmono : StrictMonoOn σ (Icc 0 1)) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S'.carrier ↔ (x, σ t) ∈ S.carrier) :
    ∃ f g, IsRelHomeomorph (pieceRim Z) (flatShadow S' W) (flatShadow S W) f g := by
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := W)).isClosed_compl hV
    (disjoint_left.2 fun x hx hxV => hx (hVW hxV))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set f : Trace.Space → Trace.Space := fun x => (x.1, (1 - u x.1) * x.2 + u x.1 * σ x.2)
    with hfdef
  set B : Set Trace.Space := W ×ˢ Icc (0 : ℝ) 1
  have hBc : IsCompact B := hW.prod isCompact_Icc
  have hf : ContinuousOn f B :=
    continuous_fst.continuousOn.prodMk
      (((continuous_const.sub (u.continuous.comp continuous_fst)).mul continuous_snd
        ).continuousOn.add ((u.continuous.comp continuous_fst).continuousOn.mul
          (hσ.comp continuous_snd.continuousOn fun x hx => hx.2)))
  have hmono' : ∀ q, StrictMonoOn (fun t => (1 - u q) * t + u q * σ t) (Icc (0 : ℝ) 1) := by
    intro q a ha b hb hab
    have hσab := hmono ha hb hab
    rcases (hu q).1.eq_or_lt with h | h
    · simp [← h, hab]
    · show (1 - u q) * a + u q * σ a < (1 - u q) * b + u q * σ b
      nlinarith [(hu q).2, mul_pos h (sub_pos.2 hσab)]
  have hfB : MapsTo f B B := fun x hx => ⟨hx.1, by
    have ha := (hmono' x.1).monotoneOn h01 hx.2 hx.2.1
    have hb := (hmono' x.1).monotoneOn hx.2 h11 hx.2.2
    simp only [h0, h1, mul_zero, add_zero, mul_one, sub_add_cancel] at ha hb
    exact ⟨ha, hb⟩⟩
  have hfi : InjOn f B := fun x hx y hy e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [← e₁] at e₂
    exact Prod.ext e₁ ((hmono' x.1).injOn hx.2 hy.2 e₂)
  have hfs : SurjOn f B B := fun y hy => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
      ((continuous_const.mul continuous_id).continuousOn.add (continuousOn_const.mul hσ) :
        ContinuousOn (fun t => (1 - u y.1) * t + u y.1 * σ t) (Icc 0 1))
      (show y.2 ∈ Icc _ _ by simpa [h0, h1] using hy.2)
    exact ⟨(y.1, t), ⟨hy.1, ht⟩, Prod.ext rfl e⟩
  have hB : ∀ {R : Knot.LinkCobordism X.link Y.link}, flatShadow R W ⊆ B := fun {R} x hx =>
    ⟨hx.2.1, hx.1⟩
  have hiff : ∀ x ∈ B, (x ∈ flatShadow S' W ↔ f x ∈ flatShadow S W) := by
    intro x hx
    refine ⟨fun ⟨_, _, p, hp, hm⟩ => ⟨(hfB hx).2, hx.1, p, hp, ?_⟩,
      fun ⟨_, _, p, hp, hm⟩ => ⟨hx.2, hx.1, p, hp, ?_⟩⟩ <;> simp only [hfdef] at hm hp ⊢ <;>
      by_cases hxV : x.1 ∈ V
    · simpa [hu1 hxV] using (hmem _ hx.2 p).1 hm
    · exact (hS.rest _ (hfB hx).2 p (hp ▸ hxV)).2 ((hS'.rest _ hx.2 p (hp ▸ hxV)).1 hm)
    · exact (hmem _ hx.2 p).2 (by simpa [hu1 hxV] using hm)
    · exact (hS'.rest _ hx.2 p (hp ▸ hxV)).2 ((hS.rest _ (hfB hx).2 p (hp ▸ hxV)).1 hm)
  have hfix : ∀ x ∈ B, x ∈ pieceRim Z → f x = x := by
    intro x hx hr
    refine Prod.ext rfl ?_
    show (1 - u x.1) * x.2 + u x.1 * σ x.2 = x.2
    rcases hr with h | h | h
    · rw [show u x.1 = 0 from hu0 (fun hi => disjoint_left.1 hZ h hi)]
      ring
    · rw [h, h0]
      ring
    · rw [h, h1]
      ring
  set g := Function.invFunOn f B
  have hgB : MapsTo g B B := fun y hy => Function.invFunOn_mem (hfs hy)
  have hfg : ∀ y ∈ B, f (g y) = y := fun y hy => Function.invFunOn_eq (hfs hy)
  have hgf : ∀ x ∈ B, g (f x) = x := fun x hx => hfi.leftInvOn_invFunOn hx
  refine ⟨f, g, hf.mono hB, ?_, fun x hx => (hiff x (hB hx)).1 hx,
    fun y hy => (hiff _ (hgB (hB hy))).2 ((hfg y (hB hy)).symm ▸ hy),
    fun x hx => hgf x (hB hx), fun y hy => hfg y (hB hy),
    fun x hx => hfix x (hB hx.1) hx.2, fun y hy => ?_⟩
  · exact ((Jordan.continuousOn_invFunOn hBc hf hfi).mono (hfs)).mono hB
  · have h := hgf y (hB hy.1)
    rwa [hfix y (hB hy.1) hy.2] at h

end EventValues

end FloerLinks
