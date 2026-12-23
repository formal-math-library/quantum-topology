/-
Two of the circles left by a tube, with all the others capped.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Boundary
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# The circles left by a tube

The surface tubed along an annulus has positive genus.  So when two of the circles left by the
tube are kept and the others are capped, its group is free, neither circle is trivial in it and
the second is not conjugate to the first or its inverse.

## Main results

* `CyclicSurgery.Split.exists_hom_two_circles`
-/

open Set Function Topology Surface FundamentalGroup Manifold3.CyclicSurgery

noncomputable section

namespace CyclicSurgery.Split

/-- A finite type can be numbered so that two given different elements come first and last. -/
theorem exists_equiv_first_last {α : Type*} [Fintype α] {m : ℕ} (hα : Fintype.card α = m + 1)
    {a b : α} (hab : a ≠ b) : ∃ e : Fin (m + 1) ≃ α, e 0 = a ∧ e (Fin.last m) = b := by
  classical
  have hm : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
    have h0 : m = 0 := by simpa using (congrArg Fin.val h).symm
    subst h0
    exact hab ((Fintype.card_le_one_iff.1 hα.le) a b)
  let e₀ : Fin (m + 1) ≃ α := (Fintype.equivFinOfCardEq hα).symm
  let e₁ := e₀.trans (Equiv.swap (e₀ 0) a)
  let e₂ := e₁.trans (Equiv.swap (e₁ (Fin.last m)) b)
  have h₁ : e₁ 0 = a := by simp [e₁]
  refine ⟨e₂, ?_, by simp [e₂]⟩
  show Equiv.swap (e₁ (Fin.last m)) b (e₁ 0) = a
  rw [h₁]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hm (e₁.injective (h₁.trans h))) hab

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hsurf : IsPathConnected S.surface)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))

include hor hbd hsurf hflat in
/-- **The tubed surface has a handle.**  With the circles left capped its group is not trivial. -/
theorem circleKernel_otherCircles_ne_top (l : ℕ) (x : S.surface) :
    S.circleKernel (S.intoTubed l x) (S.otherCircles l) ≠ ⊤ := by
  intro htop
  obtain ⟨g, -, hgen⟩ := S.exists_pairGenerators hor hbd hsurf hflat
  obtain ⟨θ₀, θ, -, -, -, -, -, -, hker, -⟩ := hgen l x
  let χ : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => if i = Sum.inr 1 then .ofAdd 1 else 1
  have hle : Subgroup.normalClosure {tubedRelator (Port.SurfaceWord.orientableWord g)} ≤ χ.ker := by
    refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 (MonoidHom.mem_ker.2 ?_))
    have hw : χ (FreeGroup.map Sum.inl (Port.SurfaceWord.orientableWord g)) = 1 := by
      simp [χ, Port.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
        commutatorElement_def]
    simp [tubedRelator, hw, commutatorElement_def]
  have h : FreeGroup.of (Sum.inr (1 : Fin 2)) ∈
      (S.circleKernel (S.intoTubed l x) (S.otherCircles l)).comap θ := by simp [htop]
  rw [hker] at h
  simpa [χ] using MonoidHom.mem_ker.1 (hle h)

include hor hbd hsurf hflat in
/-- **Two of the circles left.**  A homomorphism to a free group that kills the other circles left
by a tube and sends two given ones to elements that are not trivial and not conjugate, not even up
to inverse. -/
theorem exists_hom_two_circles {l k k' : ℕ} (hk : k ∈ S.otherCircles l)
    (hk' : k' ∈ S.otherCircles l) (hne : ¬ k ≡ k' [MOD 2 * S.num]) (x : S.tubedAt l) :
    ∃ (g : ℕ) (ψ : FundamentalGroup (S.tubedAt l) x →* FreeGroup ((Fin g × Fin 2) ⊕ Unit))
      (c d : FreeGroup ((Fin g × Fin 2) ⊕ Unit)),
      c ≠ 1 ∧ d ≠ 1 ∧ (∀ h, d ≠ h * c * h⁻¹ ∧ d ≠ h * c⁻¹ * h⁻¹) ∧
      (∀ (f : C(Circle, S.tubedAt l)) y, (∀ u, (f u : M) = S.circle k u) → RepresentsLoop y f →
        ∃ h, ψ y = h * c * h⁻¹ ∨ ψ y = h * c⁻¹ * h⁻¹) ∧
      (∀ (f : C(Circle, S.tubedAt l)) y, (∀ u, (f u : M) = S.circle k' u) → RepresentsLoop y f →
        ∃ h, ψ y = h * d * h⁻¹ ∨ ψ y = h * d⁻¹ * h⁻¹) ∧
      ∀ L : Set ℕ, (∀ i ∈ L, i ∈ S.otherCircles l ∧ ¬ i ≡ k [MOD 2 * S.num] ∧
        ¬ i ≡ k' [MOD 2 * S.num]) → S.circleKernel x L ≤ ψ.ker := by
  classical
  have hn := S.num_pos
  obtain ⟨g, hT, hTb⟩ := S.exists_isOfType_tubedAt hor hbd hsurf hflat l
  -- the circles left, numbered with the two at the ends
  let O := {i : Fin (2 * S.num) // (i : ℕ) ∈ S.otherCircles l}
  let red : ∀ {i}, i ∈ S.otherCircles l → O := fun {i} hi => ⟨⟨i % (2 * S.num),
      Nat.mod_lt _ (by omega)⟩, fun h => hi.1 ((Nat.mod_modEq i _).symm.trans h),
    fun h => hi.2 ((Nat.mod_modEq i _).symm.trans h)⟩
  let r₀ : Fin (2 * S.num) := ⟨l % (2 * S.num), Nat.mod_lt _ (by omega)⟩
  let r₁ : Fin (2 * S.num) := ⟨(l + 1) % (2 * S.num), Nat.mod_lt _ (by omega)⟩
  have hr : r₀ ≠ r₁ := fun h => by
    have h' : l ≡ l + 1 [MOD 2 * S.num] := congrArg Fin.val h
    have h'' := (Nat.modEq_iff_dvd' (Nat.le_add_right l 1)).1 h'
    rw [Nat.add_sub_cancel_left, Nat.dvd_one] at h''
    omega
  have hcard : Fintype.card O = 2 * S.num - 2 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun i : Fin (2 * S.num) =>
        (i : ℕ) ∈ S.otherCircles l) = Finset.univ \ {r₀, r₁} by
      ext i
      rw [Finset.mem_filter]
      simp [otherCircles, r₀, r₁, Nat.ModEq, Fin.ext_iff, Nat.mod_eq_of_lt i.isLt]]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hr]
  have hab : red hk ≠ red hk' := fun h => hne (congrArg (fun i : O => i.1.val) h)
  obtain ⟨m, hm⟩ : ∃ m, 2 * S.num - 2 = m + 1 := ⟨2 * S.num - 2 - 1, by
    have : 0 < Fintype.card O := Fintype.card_pos_iff.2 ⟨red hk⟩
    omega⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hab
    (Fintype.card_le_one_iff.1 (hcard.trans (by omega)).le _ _)
  obtain ⟨e, he₀, he₁⟩ := exists_equiv_first_last (hcard.trans hm) hab
  let γ : Fin (m + 1) → C(Circle, S.tubedAt l) := fun j =>
    ⟨fun u => ⟨S.circle (e j).1.val u, Or.inl (S.circle_mem_surface _ u)⟩,
      (S.circle _).continuous.subtype_mk _⟩
  rw [hm] at hT
  have hγi : ∀ j, Injective (γ j) := fun j u v h =>
    congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h))
  have hγb : ∀ j u, ¬ IsPlanarAt (γ j u) := fun j u => (hTb _).2 ⟨_, u, rfl, (e j).2⟩
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij =>
    disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ => hij (e.injective (Subtype.ext (Fin.ext
      (Nat.ModEq.eq_of_lt_of_lt (S.modEq_of_circle_eq (congrArg Subtype.val (hu.trans hv.symm)))
        (Fin.is_lt _) (Fin.is_lt _)))))
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hT γ hγi hγb hγd x
  have hγ : ∀ {i} (hi : i ∈ S.otherCircles l) (f : C(Circle, S.tubedAt l)),
      (∀ u, (f u : M) = S.circle i u) → f = γ (e.symm (red hi)) := fun {i} hi f hf =>
    ContinuousMap.ext fun u => Subtype.ext <| by
      show (f u : M) = S.circle (e (e.symm (red hi))).1.val u
      rw [hf, e.apply_symm_apply, ← S.circle_eq_of_modEq (Nat.mod_modEq i _).symm]
  let ψ := (cappedHom g m).comp Φ.toMonoidHom
  have hval : ∀ {i} (hi : i ∈ S.otherCircles l) (f : C(Circle, S.tubedAt l)) y,
      (∀ u, (f u : M) = S.circle i u) → RepresentsLoop y f → ∃ h, ∀ w,
        cappedHom g m (peripheralWord g m (e.symm (red hi))) = w →
          ψ y = h * w * h⁻¹ ∨ ψ y = h * w⁻¹ * h⁻¹ := by
    intro i hi f y hf hy
    obtain ⟨δ, y', hy', hΦy⟩ := hΦ (e.symm (red hi))
    obtain ⟨a, ha⟩ := isConj_iff.1 (hy'.isConj (hγ hi f hf ▸ hy))
    refine ⟨ψ a, fun w hw => ?_⟩
    rw [← ha, map_mul, map_mul, map_inv]
    have : ψ y' = w ^ (δ : ℤ) := by simp [ψ, hΦy, map_zpow, hw]
    rw [this]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
  have hgen : g ≠ 0 := by
    rintro rfl
    obtain ⟨s, hs⟩ := hsurf.nonempty
    have hpc := isPathConnected_iff_pathConnectedSpace.1 (S.isPathConnected_tubedAt hsurf l)
    refine S.circleKernel_otherCircles_ne_top hor hbd hsurf hflat l ⟨s, hs⟩
      ((Subgroup.eq_top_iff' _).2 fun z => ?_)
    obtain ⟨Φ', hΦ'⟩ := StableMappingClass.exists_mulEquiv_circles hT γ hγi hγb hγd
      (S.intoTubed l ⟨s, hs⟩)
    have hsur : Φ'.symm.toMonoidHom.range ≤
        S.circleKernel (S.intoTubed l ⟨s, hs⟩) (S.otherCircles l) := by
      rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
        Subgroup.closure_le]
      rintro _ ⟨_, ⟨(i | j), rfl⟩, rfl⟩
      · exact (i.elim Fin.elim0 Fin.elim0)
      obtain ⟨δ, y, hy, hΦy⟩ := hΦ' j.castSucc
      have hmem : y ∈ S.circleKernel (S.intoTubed l ⟨s, hs⟩) (S.otherCircles l) :=
        S.mem_circleKernel_of_representsLoop (e j.castSucc).2 _ (fun _ => rfl) hy
      rw [peripheralWord_castSucc] at hΦy
      show Φ'.symm (FreeGroup.of (Sum.inr j)) ∈ _
      rcases Int.units_eq_one_or δ with rfl | rfl
      · rw [show Φ'.symm (FreeGroup.of (Sum.inr j)) = y from Φ'.injective (by simp [hΦy])]
        exact hmem
      · rw [show Φ'.symm (FreeGroup.of (Sum.inr j)) = y⁻¹ from Φ'.injective (by simp [hΦy])]
        exact inv_mem hmem
    exact hsur ⟨Φ' z, Φ'.symm_apply_apply z⟩
  set c : FreeGroup ((Fin g × Fin 2) ⊕ Unit) := FreeGroup.of (Sum.inr ())
  set d := FreeGroup.map Sum.inl (Port.SurfaceWord.orientableWord g) * c with hd
  have hR : Port.SurfaceWord.orientableWord g ≠ 1 := fun h => surfaceRelator_ne_one hgen <| by
    apply FreeGroup.map_injective (handlePair g).injective
    rw [map_handlePair_surfaceRelator, h, map_one]
  have hd1 : d ≠ 1 := fun h => by
    have := congrArg (FreeGroup.lift (Sum.elim (fun _ => (1 : Multiplicative ℤ)) fun _ =>
      Multiplicative.ofAdd 1) : _ →* Multiplicative ℤ) h
    simp [d, c, Port.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn,
      Function.comp_def, commutatorElement_def] at this
  refine ⟨g, ψ, c, d, FreeGroup.of_ne_one _, hd1, fun h => Tower.mul_of_ne_conj hR () h,
    fun f y hf hy => ?_, fun f y hf hy => ?_, fun L hL => ?_⟩
  · obtain ⟨h, hh⟩ := hval hk f y hf hy
    refine ⟨h, hh c ?_⟩
    rw [← he₀, e.symm_apply_apply, cappedHom_peripheralWord hm0, if_pos rfl]
  · obtain ⟨h, hh⟩ := hval hk' f y hf hy
    refine ⟨h, ?_⟩
    have hw := hh d⁻¹ (by
      rw [← he₁, e.symm_apply_apply, cappedHom_peripheralWord hm0,
        if_neg (fun h => hm0.ne' (by simpa using congrArg Fin.val h)), if_pos rfl])
    rwa [inv_inv, or_comm] at hw
  · refine S.circleKernel_le_of_representsLoop ψ fun i hi f hf => ?_
    obtain ⟨hio, hik, hik'⟩ := hL i hi
    obtain ⟨δ, y, hy, hΦy⟩ := hΦ (e.symm (red hio))
    refine ⟨y, hγ hio f hf ▸ hy, ?_⟩
    have hne₀ : e.symm (red hio) ≠ 0 := fun h => hik <| by
      have := congrArg (fun i : O => i.1.val) ((e.symm_apply_eq.1 h).trans he₀)
      exact this
    have hne₁ : e.symm (red hio) ≠ Fin.last m := fun h => hik' <| by
      have := congrArg (fun i : O => i.1.val) ((e.symm_apply_eq.1 h).trans he₁)
      exact this
    simp [ψ, hΦy, map_zpow, cappedHom_peripheralWord hm0, hne₀, hne₁]

end CyclicSurgery.Split

end
