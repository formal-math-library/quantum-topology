/-
The handle addition for a tube between two surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.ComponentTree
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeEnd
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Indecomposable
import Canon.Lemmas.GroupTheory.TreeAction.TubedAmalgam
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Aspherical

/-!
# Handle addition for a tube between two surfaces

A surface tubed between two surfaces is not injective in its side while both are and the loops at
their punctures live there.  Then the circle of the tube moves the part of the tubed surface in
the tree of a disc, each surface is injective in its side after the filling, the circle is no
proper power, and it is aspherical.  The side after the filling may have the other surface in its
boundary: there the loops of that surface get away from the side of this one.

## Main results

* `CyclicSurgery.TubeEnd.exists_amalgamTree`
* `CyclicSurgery.TubeEnd.injective_map_of_amalgam`
* `CyclicSurgery.TubeEnd.exponent_le_one_of_amalgam`
* `CyclicSurgery.TubeEnd.isAsphericalRelator_of_amalgam`
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open TreeSpelling Manifold3.CyclicSurgery.Tower

namespace CyclicSurgery.TubeEnd

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {Q : Set T.carrier}
  {y₀ : (Qᶜ : Set T.carrier)} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] (L : LevelSide T Q N) (E₁ E₂ : TubeEnd y₀)
  (hgen : E₁.hom.range ⊔ E₂.hom.range = ⊤)
  (hjoin : E₂.hom E₂.loop = E₁.hom E₁.loop ∨ E₂.hom E₂.loop = (E₁.hom E₁.loop)⁻¹)
  (hcover : ∀ q ∈ Q, (∃ x : ({E₁.foot}ᶜ : Set E₁.surface.carrier),
      (x : E₁.surface.carrier) ∈ E₁.punctures ∧ E₁.map x = q) ∨
    ∃ x : ({E₂.foot}ᶜ : Set E₂.surface.carrier),
      (x : E₂.surface.carrier) ∈ E₂.punctures ∧ E₂.map x = q)
  (hβ₁ : Injective (E₁.sideHom L)) (hβ₂ : Injective (E₂.sideHom L))
  (halive₁ : E₁.IsAlive L) (halive₂ : E₂.IsAlive L)
  (hnot : ¬ Injective (FundamentalGroup.map L.inclusion y₀))
  (hr : E₁.sideHom L E₁.loop ≠ 1)

include hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr in
/-- **The tree of a disc of a surface tubed between two.**  The group of the tubed surface is in
pieces along the circle of the tube, keeps a part of the tree and moves all of it, the loops at
the punctures fix vertices of the part, and the circle moves it. -/
theorem exists_amalgamTree :
    let G := (E₁.sideHom L).range ⊔ (E₂.sideHom L).range
    let Per := E₁.sideHom L '' E₁.peripheral ∪ E₂.sideHom L '' E₂.peripheral
    ∃ (V : Type) (_ : MulAction (FundamentalGroup L.side (L.inclusion y₀)) V)
      (Γ : SimpleGraph V) (W : Set V) (A B : V),
      G = (FundamentalGroup.map L.inclusion y₀).range ∧
      TreeAction.IsInPieces G (E₁.sideHom L E₁.loop) Per ∧
      TreeAction.IsFreeOnEdges (FundamentalGroup L.side (L.inclusion y₀)) Γ ∧
      (Γ.induce W).Preconnected ∧ (∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) ∧
      Γ.Adj A B ∧ A ∈ W ∧ B ∈ W ∧
      (∀ ⦃x y⦄, Γ.Adj x y →
        ∃ g : FundamentalGroup L.side (L.inclusion y₀), s(g • A, g • B) = s(x, y)) ∧
      (∀ ⦃x y⦄, Γ.Adj x y → x ∈ W → y ∈ W →
        ∀ g : FundamentalGroup L.side (L.inclusion y₀), g • x ∈ W → g • y ∈ W → g ∈ G) ∧
      (∀ v ∈ W, (stabilizer G v).FG) ∧ (∀ v ∈ W, IsLocallyIndicable (stabilizer G v)) ∧
      (∀ v ∈ W, ∃ g ∈ G, g • v ≠ v) ∧ (∀ c ∈ Per, ∃ v ∈ W, c • v = v) ∧
      ∀ v ∈ W, E₁.sideHom L E₁.loop • v ≠ v := by
  intro G Per
  have hG : G = (FundamentalGroup.map L.inclusion y₀).range := by
    show ((FundamentalGroup.map L.inclusion y₀).comp E₁.hom).range ⊔
      ((FundamentalGroup.map L.inclusion y₀).comp E₂.hom).range = _
    rw [MonoidHom.range_comp, MonoidHom.range_comp, ← Subgroup.map_sup, hgen,
      ← MonoidHom.range_eq_map]
  obtain ⟨V, _, Γ, W, A, B, hT, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove, hfix⟩ :=
    L.exists_surfaceTree y₀ hnot (fun q hq W hW => by
      have key : ∀ E : TubeEnd y₀, E.IsAlive L → (∃ x : ({E.foot}ᶜ : Set E.surface.carrier),
          (x : E.surface.carrier) ∈ E.punctures ∧ E.map x = q) →
          ∃ (x : (Qᶜ : Set T.carrier)) (l : Path x x), (∀ t, (l t : T.carrier) ∈ W) ∧
            ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x)) := by
        rintro E hE ⟨⟨p, hpf⟩, hp, rfl⟩
        obtain ⟨c, hc, hc1⟩ := hE p hp
        obtain ⟨x, q, l, hl, hql⟩ := E.exists_loop_near_map hp hc hW
        exact ⟨x, l, hl, fun hn => hc1 (map_eq_one_of_loop L.inclusion hql hn)⟩
      exact (hcover q hq).elim (key E₁ halive₁) (key E₂ halive₂)) (G := G) hG
  have hPer : ∀ c ∈ Per, ∃ v ∈ W, c • v = v := by
    have key : ∀ E : TubeEnd y₀, ∀ c ∈ E.peripheral, ∃ v ∈ W, E.sideHom L c • v = v := by
      rintro E c ⟨p, hp, hc⟩
      refine hfix (E.hom c) fun K hK => ?_
      obtain ⟨x, q, l, hl, hql⟩ := E.exists_loop_near_map hp hc
        ((hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
          fun ⟨y, _, hy⟩ => y.2 (hy.symm ▸ E.map_mem _ hp))
      exact ⟨x, q, l, fun t ht => hl t ⟨_, ht, rfl⟩, hql⟩
    rintro _ (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    exacts [key E₁ c hc, key E₂ c hc]
  have hj' : E₂.sideHom L E₂.loop = E₁.sideHom L E₁.loop ∨
      E₂.sideHom L E₂.loop = (E₁.sideHom L E₁.loop)⁻¹ :=
    hjoin.imp (fun h => congrArg (FundamentalGroup.map L.inclusion y₀) h)
      fun h => (congrArg (FundamentalGroup.map L.inclusion y₀) h).trans (map_inv _ _)
  have hpieces := TreeAction.isInPieces_of_amalgam hβ₁ hβ₂ E₁.loop E₂.loop rfl hj' E₁.peripheral
    E₂.peripheral E₁.exists_forall_smul_eq E₂.exists_forall_smul_eq
  exact ⟨V, inferInstance, Γ, W, A, B, hG, hpieces, hT, hWc, hGW, hAB, hA, hB, hone, hW, hfg,
    hloc, hmove, hPer, hpieces.smul_ne hr hT hWc hGW hmove hPer⟩

include hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr in
/-- **Handle addition.**  The first surface is injective in its side after the filling. -/
theorem injective_map_of_amalgam {N' : Type} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N'] [T2Space N']
    [SigmaCompactSpace N'] (L' : LevelSide E₁.surface E₁.punctures N') {V : Set N'} {h : N' → ℝ}
    (hV : IsOpen V) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h V)
    (hreg : ∀ y ∈ V, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {Z : Set N'}
    (hZ : ∀ y ∈ Z, h y = 0) (i : C(L'.side, {y // y ∈ V ∧ 0 ≤ h y}))
    (hival : ∀ y, (i y : N') = y) (hi : ∀ y, y ∈ range i ↔ (y : N') ∉ Z)
    (π : FundamentalGroup L.side (L.inclusion y₀) →*
      FundamentalGroup L'.side (L'.inclusion (E₁.fillIncl E₁.base)))
    (hπ : ∀ c, π (E₁.sideHom L c) =
      FundamentalGroup.map L'.inclusion _ (FundamentalGroup.map E₁.fillIncl E₁.base c))
    (hker : π.ker ≤ Subgroup.normalClosure {E₁.sideHom L E₁.loop})
    (hkill : π (E₁.sideHom L E₁.loop) = 1)
    (g : C(((insert E₂.foot E₂.punctures)ᶜ : Set E₂.surface.carrier), {y // y ∈ V ∧ 0 ≤ h y}))
    (hg : ∀ x, (g x : N') ∈ Z)
    (q : Quotient (i (L'.inclusion (E₁.fillIncl E₁.base))) (g E₂.base))
    (hπ₂ : ∀ c, (FundamentalGroup.map i (L'.inclusion (E₁.fillIncl E₁.base))
      (π (E₂.sideHom L c))).toPath.trans q =
        q.trans (FundamentalGroup.map g E₂.base c).toPath) :
    Injective (FundamentalGroup.map L'.inclusion (E₁.fillIncl E₁.base)) := by
  by_contra hnot'
  obtain ⟨V₁, _, Γ, W, A, B, -, hpieces, hT, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove,
    hPer, -⟩ := exists_amalgamTree L E₁ E₂ hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr
  have := E₁.connected
  -- the punctures of the first surface stay alive
  obtain ⟨V₂, _, Γ', hT', hmove', hfix'⟩ := L'.exists_componentTree hV hh hreg hZ i hival hi
    (E₁.fillIncl E₁.base) hnot' fun p hp U hU => by
      obtain ⟨c, hc, hc1⟩ := halive₁ p hp
      obtain ⟨x, q, l, hl, hql⟩ := exists_loop_near (subset_insert _ _) E₁.disc
        E₁.isOpenEmbedding_disc E₁.disc_zero E₁.disc_inter hp hc hU
      refine ⟨E₁.fillIncl x, l.map E₁.fillIncl.continuous, fun t => hl t, fun hn => hc1 ?_⟩
      have h1 : π (E₁.sideHom L c) = 1 := by
        rw [hπ, ← FundamentalGroup.map_comp_apply]
        exact map_eq_one_of_loop (L'.inclusion.comp E₁.fillIncl) hql hn
      obtain ⟨v, hv, hcv⟩ := hPer _ (.inl ⟨c, ⟨p, hp, hc⟩, rfl⟩)
      exact congrArg Subtype.val ((hpieces.mem_normalClosure_of_map_eq_one
        (Subgroup.mem_sup_left ⟨_, rfl⟩) π hker hr hT hWc hGW hA hB hone hW hloc hmove hPer
        ⟨E₁.sideHom L c, Subgroup.mem_sup_left ⟨c, rfl⟩⟩ h1).2 v hv hcv)
  -- both surfaces fix vertices of the tree of the filled side
  have hj' : E₂.sideHom L E₂.loop = E₁.sideHom L E₁.loop ∨
      E₂.sideHom L E₂.loop = (E₁.sideHom L E₁.loop)⁻¹ :=
    hjoin.imp (fun h => congrArg (FundamentalGroup.map L.inclusion y₀) h)
      fun h => (congrArg (FundamentalGroup.map L.inclusion y₀) h).trans (map_inv _ _)
  have hPer₁ : ∀ c ∈ E₁.peripheral, ∃ w : V₂, π (E₁.sideHom L c) • w = w := by
    rintro c ⟨p, hp, hc⟩
    refine hfix' _ fun K hK => ?_
    obtain ⟨x, q, l, hl, hql⟩ := L'.exists_loop_notMem_of_near E₁.fillIncl hp
      (fun U hU => exists_loop_near (subset_insert _ _) E₁.disc E₁.isOpenEmbedding_disc
        E₁.disc_zero E₁.disc_inter hp hc hU) hK
    refine ⟨i x, q.map i, l.map i.continuous, fun t y hy hty => hl t ?_, ?_⟩
    · rwa [show l t = y from Subtype.ext ((hival _).symm.trans hty)]
    · rw [hπ, ← FundamentalGroup.map_comp_apply L'.inclusion, Path.Homotopic.Quotient.mk_map,
        ← map_inv]
      refine Eq.trans ?_ ((congrArg (fun r => r.map i) hql).trans (quotient_map_trans _ _ _))
      exact (quotient_map_trans _ _ _).symm
  have hPer₂ : ∀ c ∈ E₂.peripheral, ∃ w : V₂, π (E₂.sideHom L c) • w = w := by
    refine fun c _ => hfix' _ fun K _ => ?_
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective c⁻¹.toPath
    refine ⟨_, q, l.map g.continuous, fun t y _ hty => (hi _).1 (mem_range_self y) ?_, ?_⟩
    · rw [hival, ← hty]
      exact hg (l t)
    · rw [← map_inv, ← map_inv, ← map_inv, hπ₂, Path.Homotopic.Quotient.mk_map, hl]
      rfl
  obtain ⟨w, hw, -⟩ := TreeAction.exists_smul_eq_of_amalgam π hker hkill hr hβ₁ hβ₂ E₁.loop
    E₂.loop rfl hj' E₁.peripheral E₂.peripheral E₁.exists_forall_smul_eq E₂.exists_forall_smul_eq
    hT hWc hGW hAB hA hB hone hW hfg hloc hmove (fun c hc => hPer _ (.inl ⟨c, hc, rfl⟩))
    (fun c hc => hPer _ (.inr ⟨c, hc, rfl⟩)) hT' hPer₁ hPer₂
  obtain ⟨g, ⟨c₀, rfl⟩, hg⟩ := hmove' w
  obtain ⟨c, rfl⟩ := E₁.surjective_map_fillIncl c₀
  exact hg ((hπ c).symm ▸ hw c)

include hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr in
/-- **The circle of the tube is no proper power.**  The side of the tubed surface goes to a compact
orientable manifold, killing little more than the circle, with the two surfaces in the boundary,
and with infinite image of the tubed surface. -/
theorem exponent_le_one_of_amalgam {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hX : Canon.IsOrientableManifold 3 X) {x₁ : X}
    (π : FundamentalGroup L.side (L.inclusion y₀) →* FundamentalGroup X x₁)
    (hker : π.ker ≤ Subgroup.normalClosure {E₁.sideHom L E₁.loop})
    (hkill : π (E₁.sideHom L E₁.loop) = 1)
    (hbd₁ : ∀ c ∈ E₁.peripheral, Manifold3.IsPeripheralClass (π (E₁.sideHom L c)))
    (hbd₂ : ∀ c ∈ E₂.peripheral, Manifold3.IsPeripheralClass (π (E₂.sideHom L c)))
    (hinf : Infinite ↥(((E₁.sideHom L).range ⊔ (E₂.sideHom L).range).map π))
    (x : FundamentalGroup L.side (L.inclusion y₀))
    (hx : x ∈ (FundamentalGroup.map L.inclusion y₀).range) (k : ℕ)
    (hk : E₁.sideHom L E₁.loop = x ^ k) : k ≤ 1 := by
  obtain ⟨V, _, Γ, W, A, B, hG, hpieces, hT, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove,
    hPer, hrW⟩ := exists_amalgamTree L E₁ E₂ hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr
  set G := (E₁.sideHom L).range ⊔ (E₂.sideHom L).range
  set Per := E₁.sideHom L '' E₁.peripheral ∪ E₂.sideHom L '' E₂.peripheral
  have htf : ∀ q ∈ G.map π, IsOfFinOrder q → q = 1 := by
    intro q hq hfin
    refine congrArg Subtype.val (Manifold3.eq_one_of_isOfFinOrder_of_indecomposable hX
      {q : ↥(G.map π) | ∃ p ∈ Per, (q : FundamentalGroup X x₁) = π p}
      (fun Y _ S hS hell => hpieces.exists_smul_eq_map π hker hkill hr hT hWc hGW hAB hA hB hone
        hW hfg hloc hmove hPer hS fun p hp q hq => hell q ⟨p, hp, hq⟩)
      (G.map π).subtype Subtype.val_injective (fun q hq _ => ?_)
      (q := ⟨q, hq⟩) (Submonoid.isOfFinOrder_coe.1 hfin))
    obtain ⟨p, hp, hq⟩ := hq
    rw [Subgroup.subtype_apply, hq]
    rcases hp with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    exacts [hbd₁ c hc, hbd₂ c hc]
  let w : G := ⟨E₁.sideHom L E₁.loop, Subgroup.mem_sup_left ⟨_, rfl⟩⟩
  refine TreeAction.exponent_le_one_of_invariant (w := w) hT hGW ⟨A, hA⟩ hWc (fun y z h => ?_) hW
    hloc (fun v hv => hrW v hv) π hkill hker htf ⟨x, hG.ge hx⟩ k (Subtype.ext hk)
  obtain ⟨g, hg⟩ := hone h
  refine ⟨g⁻¹, ?_⟩
  rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [← h1, inv_smul_smul]; exact hA, by rw [← h2, inv_smul_smul]; exact hB⟩
  · exact ⟨by rw [← h2, inv_smul_smul]; exact hB, by rw [← h1, inv_smul_smul]; exact hA⟩

include hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr in
/-- **The circle of the tube is aspherical**, when it is no proper power in the tubed surface. -/
theorem isAsphericalRelator_of_amalgam
    (hroot : ∀ x ∈ (FundamentalGroup.map L.inclusion y₀).range, ∀ k : ℕ,
      E₁.sideHom L E₁.loop = x ^ k → k ≤ 1) :
    IsAsphericalRelator (E₁.sideHom L E₁.loop) := by
  obtain ⟨V, _, Γ, W, A, B, hG, -, hT, hWc, hGW, hAB, hA, hB, hone, hW, -, hloc, -, -, hrW⟩ :=
    exists_amalgamTree L E₁ E₂ hgen hjoin hcover hβ₁ hβ₂ halive₁ halive₂ hnot hr
  let w : ↥((E₁.sideHom L).range ⊔ (E₂.sideHom L).range) :=
    ⟨E₁.sideHom L E₁.loop, Subgroup.mem_sup_left ⟨_, rfl⟩⟩
  refine isAsphericalRelator_of_invariant (w := w) hT hGW ⟨A, hA⟩ hWc (fun x y h => ?_) hW hloc
    (fun v hv => hrW v hv) fun x k hk => hroot x (hG.le x.2) k (congrArg Subtype.val hk)
  obtain ⟨g, hg⟩ := hone h
  refine ⟨g⁻¹, ?_⟩
  rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [← h1, inv_smul_smul]; exact hA, by rw [← h2, inv_smul_smul]; exact hB⟩
  · exact ⟨by rw [← h2, inv_smul_smul]; exact hB, by rw [← h1, inv_smul_smul]; exact hA⟩

end CyclicSurgery.TubeEnd

end
