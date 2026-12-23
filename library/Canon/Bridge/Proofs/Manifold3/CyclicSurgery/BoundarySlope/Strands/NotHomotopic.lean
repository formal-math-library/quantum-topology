/-
No strand of a side without a band is homotopic into the capped surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Lemmas.Manifold3.CyclicSurgery.StrandsTree

/-!
# Strands outside the capped surface

At the last step of a side the group `P` of the stage receives the group of the surface tubed along
the annulus `l`, killing the other circles and injective on the surface off the pair, and filling
the annulus kills only what the circle `l` normally generates.  If `P` acts on the tree of a
compressing disc and the capped surface stays injective, the image of the tubed surface in the
filled group is bigger than that of the surface: the strand is not homotopic into it.

## Main results

* `CyclicSurgery.Split.not_range_le_range_surface`
-/

open Set MulAction Manifold3.CyclicSurgery TreeAction TreeSpelling FundamentalGroup
open scoped commutatorElement

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hsurf : IsPathConnected S.surface)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))

include hor hbd hsurf hflat in
/-- **The strand is not homotopic into the capped surface.** -/
theorem not_range_le_range_surface (hgenus : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0)
    (l : ℕ) (x : S.surface) {P Q : Type} [Group P] [Group Q]
    (F : FundamentalGroup (S.tubedAt l) (S.intoTubed l x) →* P) (p : P →* Q)
    (hF : S.circleKernel (S.intoTubed l x) (S.otherCircles l) ≤ F.ker)
    (hFi : (F.comp (FundamentalGroup.map (S.intoTubed l) x)).ker ≤
      S.circleKernel x (S.otherCircles l))
    (hp : p.ker ≤ Subgroup.normalClosure
      ((S.circleKernel x univ).map (F.comp (FundamentalGroup.map (S.intoTubed l) x))))
    (hpc : S.circleKernel x univ ≤
      (p.comp (F.comp (FundamentalGroup.map (S.intoTubed l) x))).ker)
    (hC : (p.comp (F.comp (FundamentalGroup.map (S.intoTubed l) x))).ker ≤
      S.circleKernel x univ)
    {V : Type} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected) (hGW : ∀ γ ∈ F.range, ∀ v ∈ W, γ • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃u v⦄, T.Adj u v → ∃ γ : P, s(γ • a, γ • b) = s(u, v))
    (hW : ∀ ⦃u v⦄, T.Adj u v → u ∈ W → v ∈ W → ∀ γ : P, γ • u ∈ W → γ • v ∈ W → γ ∈ F.range)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer F.range v))
    (hrfix : ∀ y : FundamentalGroup S.surface x, RepresentsLoop y (S.surfaceCircle l) →
      ∀ v ∈ W, F (FundamentalGroup.map (S.intoTubed l) x y) • v ≠ v) :
    ¬ (p.comp F).range ≤
      (p.comp (F.comp (FundamentalGroup.map (S.intoTubed l) x))).range := by
  obtain ⟨g, hg, hgen⟩ := S.exists_pairGenerators hor hbd hsurf hflat
  have hg0 : g ≠ 0 := fun h => hgenus (h ▸ hg)
  obtain ⟨θ₀, θ, hθ₀i, hθ₀s, hπker, hπs, ⟨e, he⟩, hθθ₀, hθker, hθs⟩ := hgen l x
  set Fs := F.comp (FundamentalGroup.map (S.intoTubed l) x)
  let ν := F.comp θ
  let K := S.circleKernel x univ
  let π : FreeGroup (Fin g × Fin 2) →* FundamentalGroup S.surface x ⧸ K :=
    (QuotientGroup.mk' K).comp (θ₀.comp (FreeGroup.map Sum.inl))
  have hπ : Function.Surjective π := MonoidHom.range_eq_top.1 <| by
    rw [MonoidHom.range_comp, ← (Subgroup.comap_injective (QuotientGroup.mk'_surjective K)).eq_iff,
      Subgroup.comap_map_eq, QuotientGroup.ker_mk', hπs, Subgroup.comap_top]
  have hπker' : π.ker = Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} := by
    rw [← hπker, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let ι : FundamentalGroup S.surface x ⧸ K →* Q := QuotientGroup.lift K (p.comp Fs) hpc
  have hι : Function.Injective ι := (injective_iff_map_eq_one ι).2 fun y hy => by
    induction y using QuotientGroup.induction_on with | _ z => ?_
    exact (QuotientGroup.eq_one_iff z).2 (hC hy)
  have hθ : ∀ z, θ (offCircle z) = FundamentalGroup.map (S.intoTubed l) x (θ₀ z) := fun z =>
    DFunLike.congr_fun hθθ₀ z
  have hrel : ν (tubedRelator (Port.SurfaceWord.orientableWord g)) = 1 :=
    MonoidHom.mem_ker.1 (hF (show tubedRelator (Port.SurfaceWord.orientableWord g) ∈
      (S.circleKernel (S.intoTubed l x) (S.otherCircles l)).comap θ from
        hθker ▸ Subgroup.subset_normalClosure rfl))
  have hinj : Function.Injective (ν.comp offCircle) := (injective_iff_map_eq_one _).2 fun z hz => by
    have h1 : θ₀ z ∈ S.circleKernel x (S.otherCircles l) := hFi (by
      rw [MonoidHom.mem_ker]
      simpa [Fs, ν, hθ] using hz)
    exact Subgroup.mem_bot.1 (hθ₀i ▸ h1)
  have hrange : ν.range = F.range := by
    refine le_antisymm (fun y ⟨z, hz⟩ => ⟨θ z, hz⟩) ?_
    rw [MonoidHom.range_eq_map F, ← hθs, Subgroup.map_sup, MonoidHom.map_range, sup_le_iff]
    exact ⟨le_rfl, ((Subgroup.map_eq_bot_iff _).2 hF).le.trans bot_le⟩
  -- the circle of the annulus
  let y₀ := θ₀ (FreeGroup.of (Sum.inr ()))
  have hcν : ν (circleGen (Fin g × Fin 2)) = Fs y₀ := by
    simp [ν, Fs, y₀, ← hθ]
  have hmem : y₀ ^ (e : ℤ) ∈ K :=
    S.mem_circleKernel_of_representsLoop (mem_univ l) _ (fun _ => rfl) he
  have hy₀ : y₀ ∈ K := by
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa using hmem
    · simpa using inv_mem hmem
  have hKle : K.map Fs ≤ Subgroup.normalClosure {ν (circleGen (Fin g × Fin 2))} := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, k, hk, rfl⟩ : ∃ z ∈ θ₀.range, ∃ k ∈ S.circleKernel x (S.otherCircles l),
        z * k = y := by
      have : y ∈ θ₀.range ⊔ S.circleKernel x (S.otherCircles l) := hθ₀s ▸ Subgroup.mem_top y
      rwa [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at this
    obtain ⟨w, rfl⟩ := hz
    have hkK : k ∈ K := S.circleKernel_mono x (subset_univ _) hk
    have hw : θ₀ w ∈ K := (mul_mem_cancel_right hkK).1 hy
    have hFk : Fs k = 1 := by
      have h : S.circleKernel x (S.otherCircles l) ≤ Fs.ker := by
        refine S.circleKernel_le_ker _ fun k hk f hf => ?_
        intro y c k'
        refine MonoidHom.mem_ker.1 (hF (Subgroup.subset_normalClosure
          ⟨_, hk, (S.intoTubed l).comp f, fun u => hf u, y,
            c.map (S.intoTubed l).continuous, k', ?_⟩))
        show FundamentalGroup.map (S.intoTubed l) x (FundamentalGroup.fromPath _) = _
        refine congrArg FundamentalGroup.fromPath ?_
        show Path.Homotopic.Quotient.mk _ = _
        congr 1
        simp [Path.map_trans, Path.map_symm]
      exact h hk
    rw [map_mul, hFk, mul_one]
    let N := Subgroup.normalClosure {ν (circleGen (Fin g × Fin 2))}
    -- off the circle a word is one in the surface group
    let kill : FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* FreeGroup (Fin g × Fin 2) :=
      FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)
    let q := QuotientGroup.mk' N
    have hred : q (Fs (θ₀ w)) = q (Fs (θ₀ (FreeGroup.map Sum.inl (kill w)))) := by
      refine DFunLike.congr_fun (FreeGroup.ext_hom ((q.comp Fs).comp θ₀)
        ((((q.comp Fs).comp θ₀).comp (FreeGroup.map Sum.inl)).comp kill) fun i => ?_) w
      rcases i with i | ⟨⟩
      · simp [kill]
      · simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of, Sum.elim_inr, map_one]
        exact (QuotientGroup.eq_one_iff _).2 (hcν ▸ Subgroup.subset_normalClosure rfl)
    have hK' : θ₀ (FreeGroup.map Sum.inl (kill w)) ∈ K := by
      have : QuotientGroup.mk' K (θ₀ w) =
          QuotientGroup.mk' K (θ₀ (FreeGroup.map Sum.inl (kill w))) := by
        refine DFunLike.congr_fun (FreeGroup.ext_hom ((QuotientGroup.mk' K).comp θ₀)
          ((((QuotientGroup.mk' K).comp θ₀).comp (FreeGroup.map Sum.inl)).comp kill) fun i => ?_) w
        rcases i with i | ⟨⟩
        · simp [kill]
        · simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of, Sum.elim_inr, map_one]
          exact (QuotientGroup.eq_one_iff _).2 hy₀
      exact (QuotientGroup.eq_one_iff _).1 (this.symm.trans ((QuotientGroup.eq_one_iff _).2 hw))
    have hword : q (Fs (θ₀ (FreeGroup.map Sum.inl (Port.SurfaceWord.orientableWord g)))) = 1 := by
      have h := congrArg q hrel
      rw [tubedRelator, map_mul, map_mul, map_commutatorElement, map_commutatorElement,
        show q (ν (circleGen (Fin g × Fin 2))) = 1 from
          (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl),
        commutatorElement_one_left, mul_one, map_one] at h
      rw [← h]
      simp [ν, Fs, ← hθ, offCircle_map_inl]
    have hle : Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} ≤
        (((q.comp Fs).comp θ₀).comp (FreeGroup.map Sum.inl)).ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hword)
    exact (QuotientGroup.eq_one_iff _).1 (hred.trans (hle (hπker ▸ hK')))
  refine fun hle => image_notMem_range_of_tube (g := g) hg0 hπ hπker' p ι hι ν hrel hinj
    (hp.trans (Subgroup.normalClosure_le_normal hKle)) (by rw [hcν]; exact hpc hy₀) ?_ hT hWc
    (hrange ▸ hGW) hab ha hb hone (hrange ▸ hW) ?_ ?_ ?_
  · intro i
    simp [ν, π, ι, Fs, ← hθ]
  · rw [hrange]; exact hloc
  · intro v hv hfix
    rw [hcν] at hfix
    refine hrfix _ he v hv ?_
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa [Fs] using hfix
    · rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, map_inv, map_inv, inv_smul_eq_iff]
      exact hfix.symm
  · obtain ⟨z, hz⟩ := hle ⟨θ (tubeGen (Fin g × Fin 2)), rfl⟩
    exact ⟨QuotientGroup.mk' K z, hz⟩

end CyclicSurgery.Split

end
