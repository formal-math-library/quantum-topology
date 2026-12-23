/-
Curves and squares in space are moved off countably many curves.
-/
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.CouponShrink

/-!
# General position of a drawing in space

A compact set made of finitely many arcs and disjoint embedded squares is carried off a closed
set covered by countably many curves by an orientation preserving diffeomorphism of space with
support in a given open set: first one point of each square is pushed off, then the squares are
shrunk towards these points, and last the arcs are pushed off.

## Main results

* `SkeinStructure.GraphBasis.exists_pushes_avoid`: pieces of curves pushed off, keeping a compact
  set off.
* `SkeinStructure.GraphBasis.exists_diffeomorph_avoid`: arcs and squares moved off.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter RibbonGraphB

noncomputable section

namespace SkeinStructure.GraphBasis

/-- Space in coordinates. -/
private abbrev R3 := ℝ × ℝ × ℝ
/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a point of Euclidean space, as a linear map. -/
private def coords : E3 →L[ℝ] R3 :=
  (EuclideanSpace.proj (0 : Fin 3)).prod
    ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))

/-- The coordinates of the point with given coordinates are these. -/
private theorem coords_ofCoords3 (p : R3) : coords (Skein.ofCoords3 p) = p := by
  rw [Skein.ofCoords3_apply]; rfl

/-- A point has the coordinates that give it. -/
private theorem ofCoords3_coords (x : E3) : Skein.ofCoords3 (coords x) = x := by
  rw [Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> rfl

/-- A diffeomorphism of space at the end of an isotopy from the identity keeps the orientation. -/
private theorem det3_pos_of_family (T : ℝ → R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3)
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R3)) 𝓘(ℝ, R3) ∞ fun p : ℝ × R3 => T p.1 p.2)
    (h0 : T 0 = Diffeomorph.refl 𝓘(ℝ, R3) R3 ∞) (t : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, R3) spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, R3) spaceOrientation) (T t) :=
  Manifold.Orientation.preserves_of_diffeomorph_family _ T hT h0 t

/-- **Several pushes.**  Finitely many compact pieces of smooth curves in an open set and a
compact set off a closed set covered there by countably many curves are all moved off it by an
orientation preserving diffeomorphism which fixes the points outside the open set. -/
theorem exists_pushes_avoid {W : Set R3} (hW : IsOpen W) :
    ∀ {n : ℕ} {L : Fin n → Set R3} {σ : Fin n → ℝ → R3}, (∀ j, IsCompact (L j)) →
      (∀ j, L j ⊆ W) → (∀ j, ContDiff ℝ ∞ (σ j)) → (∀ j, L j ⊆ range (σ j)) →
      ∀ {ι : Type*} [Countable ι] {Γ : Set R3}, IsClosed Γ →
      ∀ {c : ι → ℝ → R3} {D : ι → Set ℝ}, (∀ i, IsOpen (D i)) →
      (∀ i, ContDiffOn ℝ ∞ (c i) (D i)) → Γ ∩ W ⊆ ⋃ i, c i '' D i →
      ∀ {K : Set R3}, IsCompact K → Disjoint K Γ →
      ∃ φ : R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3,
        (Manifold.Orientation.ofModel 𝓘(ℝ, R3) spaceOrientation).Preserves
          (Manifold.Orientation.ofModel 𝓘(ℝ, R3) spaceOrientation) φ ∧
        (∀ x ∉ W, φ x = x) ∧ ∀ x ∈ (⋃ j, L j) ∪ K, φ x ∉ Γ := by
  have hP : 2 < Module.finrank ℝ R3 := by simp [R3]
  intro n
  induction n with
  | zero =>
    intro L σ _ _ _ _ ι _ Γ _ c D _ _ _ K _ hKΓ
    refine ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
      fun x _ => rfl, ?_⟩
    rintro x (hx | hx)
    · exact (mem_iUnion.1 hx).choose.elim0
    · exact disjoint_left.1 hKΓ hx
  | succ n ih =>
    intro L σ hL hLW hσ hLσ ι _ Γ hΓ c D hD hc hΓc K hK hKΓ
    obtain ⟨φ₁, ho₁, hfix₁, hoff₁⟩ := ih (fun j => hL j.succ) (fun j => hLW j.succ)
      (fun j => hσ j.succ) (fun j => hLσ j.succ) hΓ hD hc hΓc hK hKΓ
    have hmapsW : ∀ x ∈ W, φ₁ x ∈ W := fun x hx => by
      by_contra hn
      have h : φ₁ x = x := φ₁.injective (hfix₁ _ hn)
      exact hn (by rwa [h])
    obtain ⟨T, hT, hT0, hTfix, hToff⟩ := Manifold.exists_push_avoid hP (q := id) hW
      (fun z _ => (Diffeomorph.refl 𝓘(ℝ, R3) R3 ∞).isLocalDiffeomorph z) (injOn_id W) (hL 0)
      (hLW 0) (hσ 0) (hLσ 0) (hΓ.preimage φ₁.continuous)
      (c := fun i => φ₁.symm ∘ c i) hD
      (fun i => φ₁.symm.contMDiff.comp_contMDiffOn (hc i).contMDiffOn)
      (fun x hx => by
        rw [image_id] at hx
        obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 (hΓc ⟨hx.1, hmapsW x hx.2⟩)
        exact mem_iUnion.2 ⟨i, s, hs, by
          show φ₁.symm (c i s) = x
          rw [he]; exact φ₁.symm_apply_apply x⟩)
      ((isCompact_iUnion fun j : Fin n => hL j.succ).union hK)
      (disjoint_left.2 fun x hx => hoff₁ x hx)
    refine ⟨(T 1).trans φ₁, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact (ho₁ (T 1 x)).comp (det3_pos_of_family T hT hT0 1 x)
        (φ₁.mdifferentiable (by simp) _) ((T 1).mdifferentiable (by simp) _)
    · show φ₁ (T 1 x) = x
      rw [hTfix x (by rwa [image_id]) 1, hfix₁ x hx]
    · refine hToff x ?_
      rcases hx with hx | hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        induction j using Fin.cases with
        | zero => exact Or.inl ⟨x, hj, rfl⟩
        | succ i => exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, hj⟩))
      · exact Or.inr (Or.inr hx)

/-- Disjoint embedded squares are shrunk towards given inner points by an orientation preserving
diffeomorphism of space which fixes the points outside a given neighbourhood. -/
private theorem exists_shrink {m : ℕ} {sq : Fin m → ℝ × ℝ → R3}
    (hsq : ∀ c, ContDiff ℝ ∞ (sq c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (sq c) q))
    (hinj : InjOn (fun p : Fin m × (ℝ × ℝ) => sq p.1 p.2) {p | p.2 ∈ unitSquare})
    {U : Set R3} (hU : IsOpen U) (hsqU : ∀ c, sq c '' unitSquare ⊆ U) {μ : ℝ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) :
    ∃ φ : R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3,
      (Manifold.Orientation.ofModel 𝓘(ℝ, R3) spaceOrientation).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, R3) spaceOrientation) φ ∧
      (∀ x ∉ U, φ x = x) ∧ ∀ c, ∀ q ∈ unitSquare,
        φ (sq c q) = sq c ((1 / 2, 1 / 2) + μ • (q - (1 / 2, 1 / 2))) := by
  have hd : ∀ c q, fderiv ℝ (Skein.ofCoords3 ∘ sq c) q = Skein.ofCoords3.comp (fderiv ℝ (sq c) q) :=
    fun c q => by
      rw [fderiv_comp q Skein.ofCoords3.differentiableAt ((hsq c).differentiable (by simp) q),
        ContinuousLinearMap.fderiv]
  obtain ⟨h, ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hKU, hKfix⟩, hh⟩ :=
    Canon.Skein.exists_shrink_pieces (n := 3) (M := E3)
      (f := fun c => Skein.ofCoords3 ∘ sq c)
      (fun c => (Skein.ofCoords3.contDiff.comp (hsq c)).contMDiff) (K := fun _ => unitSquare)
      (fun _ => isCompact_Icc.prod isCompact_Icc)
      (fun _ => (convex_Icc _ _).prod (convex_Icc _ _)) (c := fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ)))
      (fun _ => mem_interior_iff_mem_nhds.2
        (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        (Icc_mem_nhds (by norm_num) (by norm_num))))
      (fun c q hq a b e => by
        rw [mfderiv_eq_fderiv, hd] at e
        exact himm c q hq ((LeftInverse.injective coords_ofCoords3) e))
      (fun p hp p' hp' e => hinj hp hp' ((LeftInverse.injective coords_ofCoords3) e))
      (hU.preimage coords.continuous)
      (fun c => by
        rintro _ ⟨q, hq, rfl⟩
        show coords (Skein.ofCoords3 (sq c q)) ∈ U
        rw [coords_ofCoords3]
        exact hsqU c (mem_image_of_mem _ hq))
      hμ hμ1
  let T : ℝ → R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3 := fun t =>
    { toFun := fun x => coords (Φ t (Skein.ofCoords3 x))
      invFun := fun x => coords ((Φ t).symm (Skein.ofCoords3 x))
      left_inv := fun x => by simp [ofCoords3_coords, coords_ofCoords3]
      right_inv := fun x => by simp [ofCoords3_coords, coords_ofCoords3]
      contMDiff_toFun := coords.contMDiff.comp ((Φ t).contMDiff.comp Skein.ofCoords3.contMDiff)
      contMDiff_invFun :=
        coords.contMDiff.comp ((Φ t).symm.contMDiff.comp Skein.ofCoords3.contMDiff) }
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R3)) 𝓘(ℝ, R3) ∞ fun p : ℝ × R3 => T p.1 p.2 :=
    coords.contMDiff.comp (hΦ.comp
      (contMDiff_fst.prodMk (Skein.ofCoords3.contMDiff.comp contMDiff_snd)))
  refine ⟨T 1, det3_pos_of_family T hT (Diffeomorph.ext fun x => ?_) 1, fun x hx => ?_,
    fun c q hq => ?_⟩
  · show coords (Φ 0 (Skein.ofCoords3 x)) = x
    rw [hΦ0, coords_ofCoords3]
  · show coords (Φ 1 (Skein.ofCoords3 x)) = x
    rw [hKfix 1 _ fun hk => hx ?_, coords_ofCoords3]
    have := hKU hk
    rwa [mem_preimage, coords_ofCoords3] at this
  · show coords (Φ 1 (Skein.ofCoords3 (sq c q))) = _
    rw [hΦ1]
    exact (congrArg coords (hh c q hq)).trans (coords_ofCoords3 _)

/-- **Arcs and squares are moved off curves.**  Let the finitely many arcs `γ r` and the disjoint
embedded squares `sq c` meet the closed set `Γ` only in the interior of the compact subset `K₀` of
the open set `W`, and let the squares lie there.  When `Γ` is covered in `W` by countably many
smooth curves, an orientation preserving diffeomorphism of space which fixes the points outside
`W` carries all the arcs and squares off `Γ`. -/
theorem exists_diffeomorph_avoid {n m : ℕ} {γ : Fin n → ℝ → R3} (hγ : ∀ r, ContDiff ℝ ∞ (γ r))
    {sq : Fin m → ℝ × ℝ → R3} (hsq : ∀ c, ContDiff ℝ ∞ (sq c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (sq c) q))
    (hinj : InjOn (fun p : Fin m × (ℝ × ℝ) => sq p.1 p.2) {p | p.2 ∈ unitSquare})
    {W K₀ : Set R3} (hW : IsOpen W) (hK₀ : IsCompact K₀) (hK₀W : K₀ ⊆ W)
    (hsqK : ∀ c, sq c '' unitSquare ⊆ interior K₀)
    {ι : Type*} [Countable ι] {Γ : Set R3} (hΓ : IsClosed Γ) {c : ι → ℝ → R3} {D : ι → Set ℝ}
    (hD : ∀ i, IsOpen (D i)) (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (D i))
    (hΓc : Γ ∩ W ⊆ ⋃ i, c i '' D i)
    (hbad : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s ∈ Γ → γ r s ∈ interior K₀) :
    ∃ φ : R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3,
      (∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
        (fderiv ℝ φ x (0, 0, 1))) ∧
      (∀ x ∉ W, φ x = x) ∧ (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, φ (γ r s) ∉ Γ) ∧
      ∀ b, ∀ q ∈ unitSquare, φ (sq b q) ∉ Γ := by
  set c₀ : ℝ × ℝ := (1 / 2, 1 / 2) with hc₀def
  have hc₀ : c₀ ∈ unitSquare := by
    simp only [hc₀def, unitSquare, mem_prod, mem_Icc]
    norm_num
  have hsqc : IsCompact (unitSquare : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  -- the part far from the bad one
  set A : Set R3 := (⋃ r, γ r '' Icc 0 1) \ interior K₀
  have hA : IsCompact A :=
    (isCompact_iUnion fun r => isCompact_Icc.image (hγ r).continuous).diff isOpen_interior
  have hAΓ : Disjoint A Γ := disjoint_left.2 fun x hx hxΓ => by
    obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx.1
    exact hx.2 (hbad r s hs hxΓ)
  -- the centres
  obtain ⟨τ, hτo, hτfix, hτoff⟩ := exists_pushes_avoid hW
    (L := fun b : Fin m => {sq b c₀}) (σ := fun b _ => sq b c₀) (fun _ => isCompact_singleton)
    (fun b => singleton_subset_iff.2
      (hK₀W (interior_subset (hsqK b (mem_image_of_mem _ hc₀)))))
    (fun _ => contDiff_const) (fun b => singleton_subset_iff.2 ⟨0, rfl⟩) hΓ hD hc hΓc hA hAΓ
  -- the factor
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ b, ∀ q ∈ unitSquare, τ (sq b (c₀ + μ • (q - c₀))) ∉ Γ :=
    eventually_all.2 fun b => hsqc.eventually_forall_of_forall_eventually fun q _ => by
      have hcont : Continuous fun x : ℝ × (ℝ × ℝ) => τ (sq b (c₀ + x.1 • (x.2 - c₀))) :=
        τ.continuous.comp ((hsq b).continuous.comp (by fun_prop))
      refine hcont.continuousAt.eventually_mem (hΓ.isOpen_compl.mem_nhds ?_)
      simpa using hτoff (sq b c₀) (Or.inl (mem_iUnion.2 ⟨b, rfl⟩))
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨η, hηo, hηfix, hηsq⟩ :=
    exists_shrink hsq himm hinj isOpen_interior hsqK hμ0 hμ1
  set g := η.trans τ with hgdef
  have hgA : ∀ x ∈ A, g x ∉ Γ := fun x hx => by
    show τ (η x) ∉ Γ
    rw [hηfix x hx.2]
    exact hτoff x (Or.inr hx)
  have hgfix : ∀ x ∉ W, g x = x := fun x hx => by
    show τ (η x) = x
    rw [hηfix x fun h => hx (hK₀W (interior_subset h)), hτfix x hx]
  have hgW : ∀ x ∈ W, g x ∈ W := fun x hx => by
    by_contra hn
    have h : g x = x := g.injective (hgfix _ hn)
    exact hn (by rwa [h])
  -- the arcs
  set B : Set R3 := g '' A ∪ g '' ⋃ b, sq b '' unitSquare
  obtain ⟨T, hTo, hTfix, hToff⟩ := exists_pushes_avoid hW
    (L := fun r : Fin n => g '' (γ r '' Icc 0 1 ∩ K₀)) (σ := fun r => g ∘ γ r)
    (fun r => ((isCompact_Icc.image (hγ r).continuous).inter_right hK₀.isClosed).image g.continuous)
    (fun r => by rintro _ ⟨x, hx, rfl⟩; exact hgW x (hK₀W hx.2))
    (fun r => g.contMDiff.contDiff.comp (hγ r))
    (fun r => by rintro _ ⟨_, ⟨⟨s, -, rfl⟩, -⟩, rfl⟩; exact ⟨s, rfl⟩)
    hΓ hD hc hΓc (K := B)
    ((hA.image g.continuous).union
      ((isCompact_iUnion fun b => hsqc.image (hsq b).continuous).image g.continuous))
    (disjoint_left.2 fun x hx => by
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hgA y hy
      · obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 hy
        show τ (η (sq b q)) ∉ Γ
        rw [hηsq b q hq]
        exact hμ b q hq)
  refine ⟨g.trans T, fun x => DGGPR.Spanning.det3_pos_of_preservesAt ?_, fun x hx => ?_,
    fun r s hs => hToff (g (γ r s)) ?_, fun b q hq => hToff (g (sq b q))
      (Or.inr (Or.inr ⟨_, mem_iUnion.2 ⟨b, q, hq, rfl⟩, rfl⟩))⟩
  · exact (hTo (g x)).comp ((hτo (η x)).comp (hηo x) (τ.mdifferentiable (by simp) _)
      (η.mdifferentiable (by simp) _)) (T.mdifferentiable (by simp) _)
      (g.mdifferentiable (by simp) _)
  · show T (g x) = x
    rw [hgfix x hx, hTfix x hx]
  · have hr : γ r s ∈ γ r '' Icc 0 1 := mem_image_of_mem _ hs
    by_cases h : γ r s ∈ interior K₀
    · exact Or.inl (mem_iUnion.2 ⟨r, _, ⟨hr, interior_subset h⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, ⟨mem_iUnion.2 ⟨r, hr⟩, h⟩, rfl⟩)

end SkeinStructure.GraphBasis

end
