/-
An isotopy of the boundary parametrisation is absorbed by a collar.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite

/-!
# Reparametrised boundaries

A homeomorphism of the model isotopic to the identity extends over a collar of the boundary to a
homeomorphism of the manifold.  In particular cobordisms whose parametrisations differ only by
the heights on the side are equivalent.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_homeomorph_of_isotopy`: the extension.
* `FiniteTypeFoundations.Cobordism.exists_homeomorph_reparamSide`: the heights moved.
* `FiniteTypeFoundations.Cobordism.equivalent_of_reparamSide`: the side reparametrised in height.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f : ℕ}

/-- **An isotopy of the model extends over the cobordism**: if the maps `Φ (·, t)` are bijections
ending at the identity, a homeomorphism of the cobordism induces `Φ (·, 0)` on the boundary. -/
theorem exists_homeomorph_of_isotopy (M : Cobordism g f)
    (Φ : C(modelSurface g f × I, modelSurface g f))
    (hbij : ∀ t, Function.Bijective fun p => Φ (p, t)) (h1 : ∀ p, Φ (p, 1) = p) :
    ∃ H : M.carrier ≃ₜ M.carrier, ∀ p, H (M.param p) = M.param (Φ (p, 0)) := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar M.isTopologicalManifold
  let e : modelSurface g f ≃ₜ boundary 3 M.carrier :=
    M.isEmbedding_param.toHomeomorph.trans (Homeomorph.setCongr M.range_param)
  let K : C(modelSurface g f × I, M.carrier) :=
    k.comp ((e : C(modelSurface g f, boundary 3 M.carrier)).prodMap (ContinuousMap.id I))
  have hK : Function.Injective K := hk.injective.comp (e.injective.prodMap Function.injective_id)
  have hK0 : ∀ p, K (p, 0) = M.param p := fun p => hk0 (e p)
  let C : Set M.carrier := (K '' {q | (q.2 : ℝ) < 1})ᶜ
  have hKimg : K '' {q | (q.2 : ℝ) < 1} = k '' {q | (q.2 : ℝ) < 1} := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(e q.1, q.2), hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(e.symm q.1, q.2), hq, ?_⟩
      show k (e (e.symm q.1), q.2) = k q
      rw [e.apply_symm_apply]
  have : CompactSpace C := isCompact_iff_compactSpace.1 (hKimg ▸ hop).isClosed_compl.isCompact
  have hC : ∀ q, K q ∈ C → q.2 = 1 := fun q hq => by
    by_contra hne
    exact hq ⟨q, lt_of_le_of_ne q.2.2.2 fun e => hne (Subtype.ext e), rfl⟩
  let src : C((modelSurface g f × I) ⊕ C, M.carrier) :=
    ⟨Sum.elim K Subtype.val, K.continuous.sumElim continuous_subtype_val⟩
  let tgt : C((modelSurface g f × I) ⊕ C, M.carrier) :=
    ⟨Sum.elim (fun q => K (Φ q, q.2)) Subtype.val,
      (K.continuous.comp (Φ.continuous.prodMk continuous_snd)).sumElim continuous_subtype_val⟩
  have hsurj : Function.Surjective src := fun z => by
    by_cases hz : z ∈ C
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
    · obtain ⟨q, -, rfl⟩ := not_not.1 hz
      exact ⟨Sum.inl q, rfl⟩
  have hq : IsQuotientMap src := src.continuous.isClosedMap.isQuotientMap src.continuous hsurj
  have hfix : ∀ q : modelSurface g f × I, K q ∈ C → K (Φ q, q.2) = K q := fun q hq => by
    obtain ⟨p, t⟩ := q
    obtain rfl : t = 1 := hC _ hq
    rw [h1]
  have hf : Function.FactorsThrough tgt src := by
    rintro (a | a) (b | b) h <;>
      simp only [src, tgt, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · rw [hK h]
    · rw [hfix a (h ▸ b.2), h]
    · rw [hfix b (h.symm ▸ a.2), h]
    · exact h
  let H : C(M.carrier, M.carrier) := hq.lift tgt hf
  have hHs : ∀ a, H (src a) = tgt a := fun a => DFunLike.congr_fun (hq.lift_comp tgt hf) a
  have hH : Function.Bijective H := by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      rw [hHs, hHs] at h
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [src, tgt, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at h ⊢
      · obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hK h)
        obtain ⟨p, t⟩ := a
        obtain ⟨p', t'⟩ := b
        obtain rfl : t = t' := e2
        rw [(hbij t).1 e1]
      · obtain ⟨p, t⟩ := a
        obtain rfl : t = 1 := hC (Φ (p, t), t) (h ▸ b.2)
        rwa [h1] at h
      · obtain ⟨p, t⟩ := b
        obtain rfl : t = 1 := hC (Φ (p, t), t) (h.symm ▸ a.2)
        rwa [h1] at h
      · exact h
    · obtain ⟨a, rfl⟩ := hsurj z
      rcases a with ⟨p, t⟩ | a
      · obtain ⟨p', hp'⟩ := (hbij t).2 p
        refine ⟨src (Sum.inl (p', t)), ?_⟩
        rw [hHs]
        exact congrArg (fun r => K (r, t)) hp'
      · exact ⟨src (Sum.inr a), by rw [hHs]; rfl⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hH) H.continuous,
    fun p => ?_⟩
  show H (M.param p) = _
  rw [← hK0 p, show K (p, 0) = src (Sum.inl (p, 0)) from rfl, hHs]
  exact hK0 _

/-- **The heights on the side may be changed** by a homeomorphism fixing the ends. -/
theorem exists_homeomorph_reparamSide (M : Cobordism g f) (φ : C(ℝ, ℝ)) (hφ : StrictMono φ)
    (hφ1 : φ 1 = 1) (hφ' : φ (-1) = -1) :
    ∃ H : M.carrier ≃ₜ M.carrier, (∀ x, H (M.top x) = M.top x) ∧
      (∀ x, H (M.bottom x) = M.bottom x) ∧
      ∀ p : sideFaces, H (M.side p) = M.side (sideAt p (φ ((p : Space) 2))) := by
  -- the straight isotopy of heights
  let τ : I → ℝ → ℝ := fun t z => (1 - (t : ℝ)) * φ z + (t : ℝ) * z
  have hτm : ∀ t, StrictMono (τ t) := fun t a b hab => by
    have := hφ hab
    have := t.2.1
    have := t.2.2
    simp only [τ]
    rcases eq_or_lt_of_le t.2.1 with e | e
    · rw [← e]; linarith
    · nlinarith
  have hτ1 : ∀ t, τ t 1 = 1 := fun t => by simp [τ, hφ1]
  have hτ' : ∀ t, τ t (-1) = -1 := fun t => by simp [τ, hφ']; ring
  have hτI : ∀ t, ∀ p : sideFaces, τ t ((p : Space) 2) ∈ Icc (-1 : ℝ) 1 := fun t p =>
    ⟨hτ' t ▸ (hτm t).monotone (abs_le.1 p.2.2).1, hτ1 t ▸ (hτm t).monotone (abs_le.1 p.2.2).2⟩
  have hcont : Continuous fun q : sideFaces × I =>
      modelSide g f (sideAt q.1 (τ q.2 ((q.1 : Space) 2))) := by
    have hz : Continuous fun q : sideFaces × I => (q.1 : Space) 2 :=
      (continuous_coord 2).comp (continuous_subtype_val.comp continuous_fst)
    have ht' : Continuous fun q : sideFaces × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (modelSide g f).continuous.comp (continuous_sideAt.comp (continuous_fst.prodMk
      (((continuous_const.sub ht').mul (φ.continuous.comp hz)).add (ht'.mul hz))))
  let sd : C(sideFaces, C(I, modelSurface g f)) := ContinuousMap.curry ⟨_, hcont⟩
  have hrim : ∀ (y : sideFaces) (t : I) (c : ℝ), ((y : Space) 2 = c) → τ t c = c →
      sideAt y (τ t ((y : Space) 2)) = y := fun y t c e ec => by
    obtain ⟨a0, a1, a2⟩ := coe_sideAt y (hτI t y)
    exact Subtype.ext (eq_iff_coord.2 ⟨a0, a1, by rw [a2, e, ec]⟩)
  obtain ⟨Ψ, hΨt, hΨs, hΨb⟩ := exists_map_modelSurface
    (ContinuousMap.curry ⟨fun q : standardSurface g × I => modelTop g f q.1,
      (modelTop g f).continuous.comp continuous_fst⟩) sd
    (ContinuousMap.curry ⟨fun q : standardSurface f × I => modelBottom g f q.1,
      (modelBottom g f).continuous.comp continuous_fst⟩)
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
      show modelTop g f x = modelSide g f (sideAt y (τ t ((y : Space) 2)))
      rw [hrim y t 1 e2 (hτ1 t)]
      exact modelTop_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
      show modelBottom g f x = modelSide g f (sideAt y (τ t ((y : Space) 2)))
      rw [hrim y t (-1) e2 (hτ' t)]
      exact modelBottom_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
  let Φ : C(modelSurface g f × I, modelSurface g f) := Ψ.uncurry
  have hΦt : ∀ x t, Φ (modelTop g f x, t) = modelTop g f x := fun x t =>
    DFunLike.congr_fun (hΨt x) t
  have hΦb : ∀ x t, Φ (modelBottom g f x, t) = modelBottom g f x := fun x t =>
    DFunLike.congr_fun (hΨb x) t
  have hΦs : ∀ y t, Φ (modelSide g f y, t) = modelSide g f (sideAt y (τ t ((y : Space) 2))) :=
    fun y t => DFunLike.congr_fun (hΨs y) t
  have hend : ∀ (y : sideFaces) (t : I), (τ t ((y : Space) 2) = 1 → (y : Space) 2 = 1) ∧
      (τ t ((y : Space) 2) = -1 → (y : Space) 2 = -1) := fun y t =>
    ⟨fun e => (hτm t).injective (e.trans (hτ1 t).symm),
      fun e => (hτm t).injective (e.trans (hτ' t).symm)⟩
  have hts : ∀ x y t, modelTop g f x = Φ (modelSide g f y, t) →
      modelTop g f x = modelSide g f y := fun x y t e => by
    rw [hΦs] at e
    obtain ⟨e0, e1, e2⟩ := modelTop_eq_modelSide_iff.1 e
    obtain ⟨a0, a1, a2⟩ := coe_sideAt y (hτI t y)
    exact modelTop_eq_modelSide_iff.2 ⟨e0.trans a0, e1.trans a1, (hend y t).1 (a2.symm.trans e2)⟩
  have hbs : ∀ x y t, modelBottom g f x = Φ (modelSide g f y, t) →
      modelBottom g f x = modelSide g f y := fun x y t e => by
    rw [hΦs] at e
    obtain ⟨e0, e1, e2⟩ := modelBottom_eq_modelSide_iff.1 e
    obtain ⟨a0, a1, a2⟩ := coe_sideAt y (hτI t y)
    exact modelBottom_eq_modelSide_iff.2
      ⟨e0.trans a0, e1.trans a1, (hend y t).2 (a2.symm.trans e2)⟩
  have hbij : ∀ t, Function.Bijective fun p => Φ (p, t) := by
    intro t
    refine ⟨fun p q e => ?_, fun p => ?_⟩
    · replace e : Φ (p, t) = Φ (q, t) := e
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases modelSurface_cases' q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rwa [hΦt, hΦt] at e
      · exact hts x y t ((hΦt x t).symm.trans e)
      · rwa [hΦt, hΦb] at e
      · exact (hts y x t ((hΦt y t).symm.trans e.symm)).symm
      · rw [hΦs, hΦs] at e
        obtain ⟨a0, a1, a2⟩ := coe_sideAt x (hτI t x)
        obtain ⟨b0, b1, b2⟩ := coe_sideAt y (hτI t y)
        have e' := modelSide_injective e
        rw [e'] at a0 a1 a2
        rw [Subtype.ext (eq_iff_coord.2 ⟨a0.symm.trans b0, a1.symm.trans b1,
          (hτm t).injective (a2.symm.trans b2)⟩) ]
      · exact (hbs y x t ((hΦb y t).symm.trans e.symm)).symm
      · rwa [hΦb, hΦt] at e
      · exact hbs x y t ((hΦb x t).symm.trans e)
      · rwa [hΦb, hΦb] at e
    · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨_, hΦt x t⟩
      · have hc : ContinuousOn (τ t) (Icc (-1) 1) :=
          ((continuous_const.mul φ.continuous).add (continuous_const.mul continuous_id)).continuousOn
        obtain ⟨z, hz, ez⟩ := intermediate_value_Icc (by norm_num) hc
          (show (x : Space) 2 ∈ Icc (τ t (-1)) (τ t 1) by
            rw [hτ1, hτ']; exact abs_le.1 x.2.2)
        refine ⟨modelSide g f (sideAt x z), (hΦs _ t).trans (congrArg _ ?_)⟩
        obtain ⟨a0, a1, a2⟩ := coe_sideAt x hz
        obtain ⟨b0, b1, b2⟩ := coe_sideAt (sideAt x z) (hτI t _)
        exact Subtype.ext (eq_iff_coord.2 ⟨b0.trans a0, b1.trans a1, by rw [b2, a2, ez]⟩)
      · exact ⟨_, hΦb x t⟩
  have h1 : ∀ p, Φ (p, 1) = p := fun p => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact hΦt x 1
    · rw [hΦs, hrim x 1 _ rfl (by simp [τ])]
    · exact hΦb x 1
  obtain ⟨H, hH⟩ := M.exists_homeomorph_of_isotopy Φ hbij h1
  refine ⟨H, fun x => (hH _).trans (congrArg M.param (hΦt x 0)),
    fun x => (hH _).trans (congrArg M.param (hΦb x 0)), fun p => (hH _).trans ?_⟩
  rw [hΦs, show τ 0 ((p : Space) 2) = φ ((p : Space) 2) by simp [τ]]
  rfl

/-- **Heights on the side do not matter.**  If a homeomorphism carries the ends of `M` to those of
`N`, and the side at height `φ z` to that at height `z`, for a continuous strictly increasing `φ`
fixing `±1`, then the cobordisms are equivalent. -/
theorem equivalent_of_reparamSide {M N : Cobordism g f} (φ : C(ℝ, ℝ)) (hφ : StrictMono φ)
    (hφ1 : φ 1 = 1) (hφ' : φ (-1) = -1) (F : M.carrier ≃ₜ N.carrier)
    (ht : ∀ x, F (M.top x) = N.top x) (hb : ∀ x, F (M.bottom x) = N.bottom x)
    (hs : ∀ p : sideFaces, F (M.side (sideAt p (φ ((p : Space) 2)))) = N.side p) :
    M.Equivalent N := by
  obtain ⟨H, hHt, hHb, hHs⟩ := M.exists_homeomorph_reparamSide φ hφ hφ1 hφ'
  refine equivalent_of_homeomorph (H.trans F) fun p => ?_
  show F (H (M.param p)) = _
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (congrArg F (hHt x)).trans (ht x)
  · exact (congrArg F (hHs x)).trans (hs x)
  · exact (congrArg F (hHb x)).trans (hb x)

end FiniteTypeFoundations.Cobordism

end
