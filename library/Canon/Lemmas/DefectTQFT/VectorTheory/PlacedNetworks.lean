import Canon.Lemmas.CGP.ReversedRibbons.Manifold
import Canon.Lemmas.DefectTQFT.VectorTheory.ExpressionValue

/-!
# The networks of ribbon graphs in a manifold

A ribbon graph coloured by vector spaces in a 3-manifold has a network of coupons there, which does
not depend on its drawing.

## Main definitions

* `DefectTQFT.Network.restrict N A`: the part of the curves of a network in a set, with all its
  coupons.

## Main results

* `RibbonGraphB.Diagram.couponAt_eq_of_isSameCoupon`: the entries of a coupon in two drawings.
* `RibbonGraphB.Diagram.map_network_congr`: the network does not depend on the drawing.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace DefectTQFT

/-- The part of the curves of a network in the set `A`, with all its coupons. -/
def Network.restrict {k X : Type*} (N : Network k X) (A : Set X) : Network k X where
  points := {x ∈ N.points | x.1 ∈ A}
  coupons := N.coupons

/-- Curves with one label only do not count. -/
theorem labels_sep {X : Type*} [TopologicalSpace X] {F : Set (X × ℕ)} {A : Set X}
    (h₁ : IsClosed (Prod.fst '' {z ∈ F | z.1 ∈ A})) (h₂ : IsClosed (Prod.fst '' {z ∈ F | z.1 ∉ A}))
    (h : ∀ z ∈ F, z.1 ∉ A → z.2 = 1) : labels {z ∈ F | z.1 ∈ A} = labels F := by
  have hu : Prod.fst '' F = Prod.fst '' {z ∈ F | z.1 ∈ A} ∪ Prod.fst '' {z ∈ F | z.1 ∉ A} := by
    rw [← image_union]
    exact congrArg _ (Set.ext fun z => by by_cases hz : z.1 ∈ A <;> simp [hz])
  have h0 : ∀ c : X → ℕ, (∀ z ∈ F, c z.1 < z.2) → ∀ x ∈ Prod.fst '' {z ∈ F | z.1 ∉ A}, c x = 0 := by
    rintro c hc _ ⟨z, hz, rfl⟩
    exact Nat.lt_one_iff.1 ((hc z hz.1).trans_eq (h z hz.1 hz.2))
  have h0' : ∀ c ∈ labels {z ∈ F | z.1 ∈ A}, ∀ x ∈ Prod.fst '' {z ∈ F | z.1 ∉ A}, c x = 0 := by
    rintro c hc _ ⟨z, hz, rfl⟩
    refine hc.2.1 _ ?_
    rintro ⟨y, hy, e⟩
    exact hz.2 (e ▸ hy.2)
  refine Set.ext fun c => ⟨fun hc => ⟨?_, fun x hx => hc.2.1 x fun h =>
    hx (image_mono (sep_subset _ _) h), fun z hz => ?_⟩, fun hc =>
      ⟨hc.1.mono (image_mono (sep_subset _ _)), fun x hx => ?_, fun z hz => hc.2.2 z hz.1⟩⟩
  · rw [hu]
    exact hc.1.union_of_isClosed (continuousOn_const.congr (h0' c hc)) h₁ h₂
  · by_cases hA : z.1 ∈ A
    · exact hc.2.2 z ⟨hz, hA⟩
    · rw [h0' c hc _ ⟨z, ⟨hz, hA⟩, rfl⟩, h z hz hA]
      exact one_pos
  · by_cases hx' : x ∈ Prod.fst '' F
    · rw [hu] at hx'
      exact h0 c hc.2.2 x (hx'.resolve_left hx)
    · exact hc.2.1 x hx'

end DefectTQFT

namespace RibbonGraphB.Diagram

open RibbonDiagramB.VectorSpaces CGP.ReversedRibbons

variable {k : Type u} [Field k] {A B A' B' : Boundary (FGModuleCat.{u} k)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ψ ψ' : ℝ × ℝ × ℝ → M} {N N' : Set (ℝ × ℝ × ℝ)}

/-- **The entries of a coupon in two drawings**: when two diagrams are placed in a manifold so that
they share a coupon and the ribbons on it, its entries there are the same. -/
theorem couponAt_eq_of_isSameCoupon {D : Diagram A B} {D' : Diagram A' B'}
    {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
      (ψ' ∘ unitSquare.domRestrict (D'.plaque c')))
    (hcol : Arrow.mk (D.colouring.coupon c) = Arrow.mk (D'.colouring.coupon c'))
    (hN : ∀ q ∈ unitSquare, D.plaque c q ∈ N) (hinj : InjOn ψ N)
    (hN' : ∀ q ∈ unitSquare, D'.plaque c' q ∈ N') (hinj' : InjOn ψ' N')
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c q)))
    (hψ' : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (D'.plaque c' q))
    (hto : ∀ z ∈ D.figure.1, z.1 ∈ N → (∃ q ∈ unitSquare, ψ' (D'.plaque c' q) = ψ z.1) →
      ∃ z' ∈ D'.figure.1, z'.1 ∈ N' ∧ ψ' z'.1 = ψ z.1)
    (hfrom : ∀ z' ∈ D'.figure.1, z'.1 ∈ N' → (∃ q ∈ unitSquare, ψ (D.plaque c q) = ψ' z'.1) →
      ∃ z ∈ D.figure.1, z.1 ∈ N ∧ ψ z.1 = ψ' z'.1 ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.1 : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z'.1 z'.2.1 ∧
        z.2.2.2 = z'.2.2.2) :
    (ψ' '' (D'.couponAt c').1, fun l : M → ℕ => (D'.couponAt c').2 (l ∘ ψ')) =
      (ψ '' (D.couponAt c).1, fun l : M → ℕ => (D.couponAt c).2 (l ∘ ψ)) := by
  have hrow := map_legs_eq_of_isSameCoupon (g := id) hsame hN hinj hN' hinj' hψ hψ' hto hfrom
  have hends := map_ends_eq_of_isSameCoupon hsame hN hinj hN' hinj' hto fun z' hz' hn hq => by
    obtain ⟨z, hz, hzN, e, -⟩ := hfrom z' hz' hn hq
    exact ⟨z, hz, hzN, e⟩
  have hrow' : D'.couponRow c' = D.couponRow c :=
    Prod.ext (hrow false) (Prod.ext (hrow true) hcol.symm)
  refine Prod.ext ?_ (funext fun l => ?_)
  · simp only [couponAt, ← image_comp]
    have := hsame.range_eq
    rw [range_comp, range_comp, range_domRestrict, range_domRestrict, ← image_comp,
      ← image_comp] at this
    exact this
  · have key : ∀ top, ((D'.graph.legs c' top).map fun b => (l ∘ ψ') (D'.strand b.1 (level b.2))) =
        (D.graph.legs c top).map fun b => (l ∘ ψ) (D.strand b.1 (level b.2)) := fun top => by
      have := congrArg (List.map l) (hends top)
      rw [List.map_map, List.map_map] at this
      exact this
    simp only [couponAt, key, hrow']

variable {T T' : Diagram (Boundary.empty : Boundary (FGModuleCat.{u} k)) Boundary.empty}

theorem coupons_map_subset (hψ : IsPlacement I T N ψ) (hψ' : IsPlacement I T' N' ψ')
    (h : Figure.image I ψ (partFigure T N) = Figure.image I ψ' (partFigure T' N')) :
    (T.network.map ψ).coupons ⊆ (T'.network.map ψ').coupons := by
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  have hk : (ψ ∘ unitSquare.domRestrict (T.plaque c), Arrow.mk (T.colouring.coupon c)) ∈
      (Figure.image I ψ (partFigure T N)).2 := ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
  rw [h] at hk
  obtain ⟨_, ⟨c', rfl⟩, hcol, hsame⟩ := hk
  refine ⟨_, ⟨c', rfl⟩, couponAt_eq_of_isSameCoupon hsame.symm hcol (hψ.plaque_mem c) hψ.injOn
    (hψ'.plaque_mem c') hψ'.injOn (fun q hq => ⟨hψ.mdifferentiableAt _ (hψ.plaque_mem c q hq),
      hψ.injective_mfderiv _ (hψ.plaque_mem c q hq)⟩)
    (fun q hq => hψ'.mdifferentiableAt _ (hψ'.plaque_mem c' q hq)) (fun z hz hn _ => ?_)
    fun z hz hn _ => ?_⟩
  · obtain ⟨y, hy, e⟩ := (congrArg Prod.fst h).le ⟨z, ⟨hz, hn⟩, rfl⟩
    exact ⟨y, hy.1, hy.2, congrArg Sigma.fst e⟩
  · obtain ⟨y, hy, e⟩ := (congrArg Prod.fst h).ge ⟨z, ⟨hz, hn⟩, rfl⟩
    exact ⟨y, hy.1, hy.2, congrArg Sigma.fst e, congrArg (fun w : Σ x : M, TangentSpace I x ×
      TangentSpace I x × FGModuleCat k => (w.2.1 : E)) e, congrArg (fun w : Σ x : M,
        TangentSpace I x × TangentSpace I x × FGModuleCat k => w.2.2.2) e⟩

omit [IsManifold I ∞ M] in
theorem points_map_restrict (T : Diagram A B) (N : Set (ℝ × ℝ × ℝ)) (ψ : ℝ × ℝ × ℝ → M) :
    ((T.network.restrict N).map ψ).points = (fun z => (z.1, Module.finrank k z.2.2.2)) ''
      (Figure.image I ψ ({z ∈ T.figure.1 | z.1 ∈ N}, T.figure.2)).1 := by
  simp only [DefectTQFT.Network.map, DefectTQFT.Network.restrict, network, Figure.image,
    image_image]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hn⟩, rfl⟩
    exact ⟨z, ⟨hz, hn⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    exact ⟨_, ⟨⟨z, hz, rfl⟩, hn⟩, rfl⟩

/-- **The network of a ribbon graph in a manifold** does not depend on its drawing. -/
theorem map_network_congr (hψ : IsPlacement I T N ψ) (hψ' : IsPlacement I T' N' ψ')
    (h : Figure.image I ψ (partFigure T N) = Figure.image I ψ' (partFigure T' N')) :
    (T.network.restrict N).map ψ = (T'.network.restrict N').map ψ' := by
  refine DefectTQFT.Network.ext ?_ ((coupons_map_subset hψ hψ' h).antisymm
    (coupons_map_subset hψ' hψ h.symm))
  rw [points_map_restrict (I := I), points_map_restrict (I := I)]
  exact congrArg _ (congrArg Prod.fst h)

omit [IsManifold I ∞ M] in
/-- **The value of the network of a ribbon graph in a manifold** is the contraction of the coupons
of a drawing; curves with one label only may be left out. -/
theorem value_map_restrict [T2Space M] (hψ : IsPlacement I T N ψ)
    (h₁ : IsClosed (Prod.fst '' {z ∈ T.network.points | z.1 ∈ N}))
    (h₂ : IsClosed (Prod.fst '' {z ∈ T.network.points | z.1 ∉ N}))
    (h : ∀ z ∈ T.network.points, z.1 ∉ N → z.2 = 1) :
    ((T.network.restrict N).map ψ).value (fun _ => True) = T.contraction := by
  have hl := DefectTQFT.labels_sep h₁ h₂ h
  have hN : Prod.fst '' {z ∈ T.network.points | z.1 ∈ N} ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hreg : (T.network.restrict N).IsRegular :=
    { T.isRegular_network with
      finite_labels := (congrArg Set.Finite hl).mpr T.isRegular_network.finite_labels
      congr := by
        rintro _ ⟨q, rfl⟩ c c' h
        have key : ∀ top, ∀ b ∈ T.graph.legs q top,
            c (T.strand b.1 (level b.2)) = c' (T.strand b.1 (level b.2)) := fun top b hb => by
          obtain ⟨z, hz, e⟩ := T.strand_mem_points_network b.1 (level_mem b.2)
          obtain ⟨y, hy, hleg, -⟩ := T.exists_isLegAt hb
          exact h ⟨z, ⟨hz, e ▸ hleg ▸ hψ.plaque_mem _ _ (mem_unitSquare_level hy top)⟩, e⟩
        exact congrArg₂ (couponEntry (T.couponRow q)) (List.map_congr_left (key false))
          (List.map_congr_left (key true)) }
  have hcpt : IsCompact (Prod.fst '' (T.network.restrict N).points) := by
    refine IsCompact.of_isClosed_subset ?_ h₁ (image_mono (sep_subset _ _))
    rw [image_fst_points_network]
    exact isCompact_iUnion fun r => isCompact_Icc.image (T.strand_contDiff r).continuous
  refine (DefectTQFT.Network.value_map (P₁ := fun _ => True) hreg hcpt
    (fun x hx => (hψ.mdifferentiableAt x (hN hx)).continuousAt.continuousWithinAt)
    (hψ.injOn.mono hN) (hψ.injOn.mono ?_) fun _ _ => Iff.rfl).trans ?_
  · refine iUnion₂_subset ?_
    rintro _ ⟨q, rfl⟩ _ ⟨p, hp, rfl⟩
    exact hψ.plaque_mem q p hp
  · rw [← value_network]
    exact congrArg (fun s => ∑ᶠ c ∈ {c | c ∈ s ∧ True}, T.network.weight c) hl

end RibbonGraphB.Diagram

end
