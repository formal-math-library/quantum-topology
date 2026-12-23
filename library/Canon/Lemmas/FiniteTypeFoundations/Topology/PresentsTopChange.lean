/-
Two cobordisms presented by one bottom-top tangle differ by a change of the top parametrisation
which acts trivially on the fundamental group.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceLoopsFix
import Canon.Lemmas.Surface.HomotopicallyAperiodic.CatMap

/-!
# The change of the top parametrisation between presented cobordisms

If a tangle presents `M` and `M'`, the exterior of the tangle identifies the two manifolds, their
sides and their bottoms, and the two tops differ by a homeomorphism of `F_g` fixed on the rim.
As both tops send the based loops to the same classes of the dug face, this homeomorphism is the
identity on the fundamental group; an isotopy of it to the identity relative to the rim is
absorbed by a collar and makes `M` and `M'` equivalent.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_homeomorph_top_of_isotopy`: the absorption.
* `FiniteTypeFoundations.BottomTopTangle.Presents.exists_topChange`: the change of the top.
-/

open Set Topology Function FundamentalGroup
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- An isotopy of the top relative to the rim, ending at the identity, is induced on the top by a
homeomorphism of the cobordism which fixes the rest of the boundary. -/
theorem Cobordism.exists_homeomorph_top_of_isotopy {g f : ℕ} (M : Cobordism g f)
    (W : C(I × standardSurface g, standardSurface g)) (h1 : ∀ x, W (1, x) = x)
    (hbij : ∀ s, Bijective fun x => W (s, x))
    (hfix : ∀ s (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 → W (s, x) = x) :
    ∃ H : M.carrier ≃ₜ M.carrier, (∀ x, H (M.top x) = M.top (W (0, x))) ∧
      (∀ p, H (M.side p) = M.side p) ∧ ∀ x, H (M.bottom x) = M.bottom x := by
  have hrim : ∀ {x : standardSurface g} {y : sideFaces}, modelTop g f x = modelSide g f y →
      max |(x : Space) 0| |(x : Space) 1| = 1 := fun {x y} e => by
    obtain ⟨e0, e1, -⟩ := modelTop_eq_modelSide_iff.1 e
    rw [e0, e1]
    exact y.2.1
  obtain ⟨m, ht, hs, hb⟩ := exists_map_modelSurface
    (ContinuousMap.curry ((modelTop g f).comp (W.comp
      (⟨Prod.swap, continuous_swap⟩ : C(standardSurface g × I, I × standardSurface g)))))
    (ContinuousMap.curry ((modelSide g f).comp ContinuousMap.fst : C(sideFaces × I, _)))
    (ContinuousMap.curry ((modelBottom g f).comp ContinuousMap.fst : C(standardSurface f × I, _)))
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
      show modelTop g f (W (t, x)) = modelSide g f y
      rw [hfix t x (by rw [e0, e1]; exact y.2.1)]
      exact modelTop_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t =>
      modelBottom_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
  have hΦt : ∀ x t, m.uncurry (modelTop g f x, t) = modelTop g f (W (t, x)) :=
    fun x t => DFunLike.congr_fun (ht x) t
  have hΦs : ∀ y t, m.uncurry (modelSide g f y, t) = modelSide g f y :=
    fun y t => DFunLike.congr_fun (hs y) t
  have hΦb : ∀ x t, m.uncurry (modelBottom g f x, t) = modelBottom g f x :=
    fun x t => DFunLike.congr_fun (hb x) t
  -- a point of the top that is carried to a point of the rim is that point
  have hback : ∀ t x y, modelTop g f (W (t, x)) = modelSide g f y → W (t, x) = x :=
    fun t x y e => (hbij t).injective (hfix t _ (hrim e))
  have hbijΦ : ∀ t, Bijective fun p => m.uncurry (p, t) := fun t => by
    refine ⟨fun p p' e => ?_, fun p => ?_⟩
    · simp only at e
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases modelSurface_cases' p' with ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨x', rfl⟩ <;>
        simp only [hΦt, hΦs, hΦb] at e
      · exact congrArg _ ((hbij t).injective (modelTop_injective e))
      · rw [← e, hback t x x' e]
      · exact absurd e (modelTop_ne_modelBottom _ _)
      · rw [e, hback t x' x e.symm]
      · exact e
      · exact e
      · exact absurd e.symm (modelTop_ne_modelBottom _ _)
      · exact e
      · exact e
    · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain ⟨y, rfl⟩ := (hbij t).surjective x
        exact ⟨modelTop g f y, hΦt y t⟩
      · exact ⟨_, hΦs x t⟩
      · exact ⟨_, hΦb x t⟩
  obtain ⟨H, hH⟩ := M.exists_homeomorph_of_isotopy m.uncurry hbijΦ fun p => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hΦt, h1]
    · rw [hΦs]
    · rw [hΦb]
  exact ⟨H, fun x => (hH _).trans (congrArg M.param (hΦt x 0)),
    fun p => (hH _).trans (congrArg M.param (hΦs p 0)),
    fun x => (hH _).trans (congrArg M.param (hΦb x 0))⟩

/-- Two paths in the source of an embedding whose images are homotopic, within its range and
relative to the ends, to one loop are homotopic. -/
theorem homotopic_of_homotopicWithin_embedding {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {k : C(Y, X)} (hk : IsEmbedding k) {S : Set X} (hS : range k = S) {b : X} {y : Y}
    {p q : Path y y} {l : I → X} (hp : HomotopicWithin S b (fun s => k (p s)) l)
    (hq : HomotopicWithin S b (fun s => k (q s)) l) : p.Homotopic q := by
  subst hS
  obtain ⟨A, a0, a1, ae, amem⟩ := hp
  obtain ⟨B, b0, b1, be, bmem⟩ := hq
  have hky : k y = b := (congrArg k p.source).symm.trans ((a0 0).symm.trans (ae 0).1)
  let pull : ∀ (F : C(I × I, X)), (∀ z, F z ∈ range k) → C(I × I, Y) := fun F hF =>
    ⟨fun z => hk.toHomeomorph.symm ⟨F z, hF z⟩, by fun_prop⟩
  have hpull : ∀ F hF z, k (pull F hF z) = F z := fun F hF z =>
    congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply ⟨F z, hF z⟩)
  let r : Path y y :=
    { toFun := fun s => pull A amem (1, s)
      continuous_toFun := by fun_prop
      source' := hk.injective ((hpull _ _ _).trans ((ae 1).1.trans hky.symm))
      target' := hk.injective ((hpull _ _ _).trans ((ae 1).2.trans hky.symm)) }
  have key : ∀ (p : Path y y) (F : C(I × I, X)) (hF : ∀ z, F z ∈ range k),
      (∀ s, F (0, s) = k (p s)) → (∀ s, F (1, s) = l s) →
      (∀ t, F (t, 0) = b ∧ F (t, 1) = b) → p.Homotopic r := fun p F hF f0 f1 fe =>
    ⟨{  toContinuousMap := pull F hF
        map_zero_left := fun s => hk.injective ((hpull _ _ _).trans (f0 s))
        map_one_left := fun s =>
          hk.injective ((hpull _ _ _).trans ((f1 s).trans (((hpull _ _ _).trans (a1 s)).symm)))
        prop' := fun t s hs => hk.injective ((hpull _ _ _).trans (by
          rcases hs with rfl | rfl
          · exact (fe t).1.trans ((congrArg k p.source).trans hky).symm
          · exact (fe t).2.trans ((congrArg k p.target).trans hky).symm)) }⟩
  exact (key p A amem a0 a1 ae).trans (key q B bmem b0 b1 be).symm

namespace BottomTopTangle.Presents

variable {g f : ℕ} {T : BottomTopTangle g f} {M M' : Cobordism g f}

/-- **Two cobordisms presented by one tangle** differ by a homeomorphism `h` of `F_g` fixed on
the rim which is the identity on `π₁(F_g, *)`, and they are equivalent as soon as `h` is isotopic
to the identity relative to the rim. -/
theorem exists_topChange (hM : T.Presents M) (hM' : T.Presents M') :
    ∃ (h : standardSurface g ≃ₜ standardSurface g)
      (hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x),
      (∀ a, mapOfEq (h : C(standardSurface g, standardSurface g))
        (hrim (surfaceBasepoint g) (by simp [surfaceBasepoint])) a = a) ∧
      ((∃ W : C(I × standardSurface g, standardSurface g), (∀ x, W (0, x) = x) ∧
          (∀ x, W (1, x) = h x) ∧ (∀ s, Bijective fun x => W (s, x)) ∧
          ∀ s (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 → W (s, x) = x) →
        M.Equivalent M') := by
  obtain ⟨j, hj, hjr, hjs, hjf, hjt, hjT, hjl⟩ := hM
  obtain ⟨j', hj', hjr', hjs', hjf', hjt', hjT', hjl'⟩ := hM'
  let F : M.carrier ≃ₜ M'.carrier :=
    hj.toHomeomorph.trans ((Homeomorph.setCongr (hjr.trans hjr'.symm)).trans
      hj'.toHomeomorph.symm)
  have hF : ∀ a, j' (F a) = j a := fun a => congrArg Subtype.val
    (hj'.toHomeomorph.apply_symm_apply ⟨j a, (hjr.trans hjr'.symm).subset ⟨a, rfl⟩⟩)
  have hFeq : ∀ {a b}, j' b = j a → F a = b := fun e => hj'.injective ((hF _).trans e.symm)
  have hjTop : IsEmbedding (j.comp M.top) := hj.comp
    (M.isEmbedding_param.comp
      ((modelTop g f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  have hjTop' : IsEmbedding (j'.comp M'.top) := hj'.comp
    (M'.isEmbedding_param.comp
      ((modelTop g f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  let h : standardSurface g ≃ₜ standardSurface g :=
    hjTop.toHomeomorph.trans ((Homeomorph.setCongr (hjT.trans hjT'.symm)).trans
      hjTop'.toHomeomorph.symm)
  have hh : ∀ x, j' (M'.top (h x)) = j (M.top x) := fun x => congrArg Subtype.val
    (hjTop'.toHomeomorph.apply_symm_apply
      ⟨j (M.top x), (hjT.trans hjT'.symm).subset ⟨x, rfl⟩⟩)
  have hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x :=
    fun x hx => by
      let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
      have hy : modelTop g f x = modelSide g f y :=
        modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, ?_⟩
      · refine hjTop'.injective ((hh x).trans ?_)
        show j (M.param (modelTop g f x)) = j' (M'.param (modelTop g f x))
        rw [hy]
        exact (hjs y).trans (hjs' y).symm
      · rfl
  refine ⟨h, hfix, fun a => ?_, ?_⟩
  · have key : ∀ (γ : Path (surfaceBasepoint g) (surfaceBasepoint g)) {b : T.carrier}
        {l : I → T.carrier}, HomotopicWithin (T.dugFace true) b (fun s => j (M.top (γ s))) l →
        HomotopicWithin (T.dugFace true) b (fun s => j' (M'.top (γ s))) l →
        mapOfEq (h : C(standardSurface g, standardSurface g))
          (hfix (surfaceBasepoint g) (by simp [surfaceBasepoint]))
          (fromPath (Path.Homotopic.Quotient.mk γ)) =
          fromPath (Path.Homotopic.Quotient.mk γ) := fun γ b l hp hq => by
      rw [mapOfEq_fromPath_mk]
      refine congrArg fromPath (Path.Homotopic.Quotient.eq.2
        (homotopic_of_homotopicWithin_embedding hjTop' hjT' ?_ hq))
      obtain ⟨A, a0, a1, ae, amem⟩ := hp
      exact ⟨A, fun s => (a0 s).trans (hh (γ s)).symm, a1, ae, amem⟩
    refine DFunLike.congr_fun (SurfaceLoops.eq_id_of_fix_alphaLoop_betaLoop fun x hx => ?_) a
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [key _ (hjl i).1 (hjl' i).1, key _ (hjl i).2 (hjl' i).2]
  · rintro ⟨W, hW0, hW1, hWb, hWfix⟩
    have hfix' : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
        h.symm x = x := fun x hx => (h.symm_apply_eq).2 (hfix x hx).symm
    obtain ⟨H, hHt, hHs, hHb⟩ := M.exists_homeomorph_top_of_isotopy
      ⟨fun p => h.symm (W p), by fun_prop⟩ (fun x => (h.symm_apply_eq).2 (hW1 x))
      (fun s => h.symm.bijective.comp (hWb s))
      (fun s x hx => (congrArg h.symm (hWfix s x hx)).trans (hfix' x hx))
    refine Cobordism.equivalent_of_homeomorph (H.trans F) fun p => ?_
    show F (H (M.param p)) = M'.param p
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [show M.param (modelTop g f x) = M.top x from rfl, hHt]
      show F (M.top (h.symm (W (0, x)))) = _
      rw [hW0]
      exact hFeq ((congrArg (fun z => j' (M'.top z)) (h.apply_symm_apply x).symm).trans (hh _))
    · rw [show M.param (modelSide g f x) = M.side x from rfl, hHs]
      exact hFeq ((hjs' x).trans (hjs x).symm)
    · rw [show M.param (modelBottom g f x) = M.bottom x from rfl, hHb]
      refine hFeq ?_
      rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with
        ⟨⟨i, t, ζ⟩, rfl⟩ | hx
      · obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = ζ := ⟨_, Circle.exp_arg ζ⟩
        have e : (handleTube f (i, t, Circle.exp θ) : Space) = handleTubePoint i t θ := by
          rw [handleTube_exp, coe_tubeStrip i t.2]
        exact (hjt' i t θ _ e).trans (hjt i t θ _ e).symm
      · let q' : standardSurface 0 := ⟨x, square_mem x.2.1 x.2.2.1 hx⟩
        exact (hjf' x q' rfl).trans (hjf x q' rfl).symm

end BottomTopTangle.Presents

end FiniteTypeFoundations

end
