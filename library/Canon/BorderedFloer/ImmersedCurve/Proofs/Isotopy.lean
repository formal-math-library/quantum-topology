/-
`CFD` depends only on the isotopy class of the parametrisation.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Assembly
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.BorderedFloer.DiagramTransport
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# Isotopic parametrisations have the same `CFD`

Two changes of parametrisation of the torus that move the lattice alike differ by a homeomorphism
of the torus homotopic to the identity, hence isotopic to it.  Run through a collar of the boundary
the isotopy gives a homeomorphism of the manifold that carries one parametrisation to the other and
a diagram of one to a diagram of the other.  So the theorem on the curve invariant needs no more
than the uniqueness of `CFD` in each parametrisation.

Route: Baer's theorem for the torus and the collar theorem for topological manifolds.

## Main statements

* `BorderedFloer.exists_homeomorph_comp_torusChange`: the homeomorphism of the manifold.
* `BorderedFloer.isCFD_comp_torusChange`: the type D structure is kept.
* `BorderedFloer.exists_immersedCurveInvariant_of_unique`: the theorem on the curve invariant
  from existence, uniqueness, extendability and the behaviour under a twist.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace BorderedFloer

/-- An isotopy of a space that parametrises the boundary of a compact manifold, ending at the
identity, is induced on the boundary by a homeomorphism of the manifold. -/
theorem exists_homeomorph_of_boundaryIsotopy {n : ℕ} [NeZero n] {X T : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [CompactSpace X] (hX : IsTopologicalManifold n X)
    (e : T ≃ₜ boundary n X) (Φ : C(T × I, T)) (hbij : ∀ t, Function.Bijective fun p => Φ (p, t))
    (h1 : ∀ p, Φ (p, 1) = p) : ∃ H : X ≃ₜ X, ∀ p, H (e p) = e (Φ (p, 0)) := by
  have := hX.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar hX
  have : CompactSpace (boundary n X) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isCompact
  have : CompactSpace T := e.symm.compactSpace
  let K : C(T × I, X) := k.comp ((e : C(T, boundary n X)).prodMap (ContinuousMap.id I))
  have hK : Function.Injective K := hk.injective.comp (e.injective.prodMap Function.injective_id)
  have hK0 : ∀ p, K (p, 0) = e p := fun p => hk0 (e p)
  let C : Set X := (K '' {q | (q.2 : ℝ) < 1})ᶜ
  have hKimg : K '' {q | (q.2 : ℝ) < 1} = k '' {q | (q.2 : ℝ) < 1} := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(e q.1, q.2), hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(e.symm q.1, q.2), hq, by simp [K]⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 (hKimg ▸ hop).isClosed_compl.isCompact
  have hC : ∀ q, K q ∈ C → q.2 = 1 := fun q hq => by
    by_contra hne
    exact hq ⟨q, lt_of_le_of_ne q.2.2.2 fun h => hne (Subtype.ext h), rfl⟩
  let src : C((T × I) ⊕ C, X) :=
    ⟨Sum.elim K Subtype.val, K.continuous.sumElim continuous_subtype_val⟩
  let tgt : C((T × I) ⊕ C, X) :=
    ⟨Sum.elim (fun q => K (Φ q, q.2)) Subtype.val,
      (K.continuous.comp (Φ.continuous.prodMk continuous_snd)).sumElim continuous_subtype_val⟩
  have hsurj : Function.Surjective src := fun z => by
    by_cases hz : z ∈ C
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
    · obtain ⟨q, -, rfl⟩ := not_not.1 hz
      exact ⟨Sum.inl q, rfl⟩
  have hq : IsQuotientMap src :=
    src.continuous.isClosedMap.isQuotientMap src.continuous hsurj
  have hfix : ∀ q : T × I, K q ∈ C → K (Φ q, q.2) = K q := fun ⟨p, t⟩ hq => by
    obtain rfl : t = 1 := hC _ hq
    rw [h1]
  have hf : Function.FactorsThrough tgt src := by
    rintro (a | a) (b | b) h <;>
      simp only [src, tgt, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · rw [hK h]
    · rw [hfix a (h ▸ b.2), h]
    · rw [hfix b (h.symm ▸ a.2), h]
    · exact h
  let H : C(X, X) := hq.lift tgt hf
  have hHs : ∀ a, H (src a) = tgt a := fun a => DFunLike.congr_fun (hq.lift_comp tgt hf) a
  have hH : Function.Bijective H := by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      rw [hHs, hHs] at h
      rcases a with ⟨p, t⟩ | a <;> rcases b with ⟨p', t'⟩ | b <;>
        simp only [src, tgt, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at h ⊢
      · obtain ⟨e1, rfl⟩ := Prod.mk_inj.1 (hK h)
        rw [(hbij t).1 e1]
      · obtain rfl : t = 1 := hC (Φ (p, t), t) (h ▸ b.2)
        rwa [h1] at h
      · obtain rfl : t' = 1 := hC (Φ (p', t'), t') (h.symm ▸ a.2)
        rwa [h1] at h
      · exact h
    · obtain ⟨⟨p, t⟩ | a, rfl⟩ := hsurj z
      · obtain ⟨p', hp'⟩ := (hbij t).2 p
        exact ⟨src (Sum.inl (p', t)), (hHs _).trans (congrArg (fun r => K (r, t)) hp')⟩
      · exact ⟨src (Sum.inr a), hHs _⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hH) H.continuous,
    fun p => ?_⟩
  show H (e p : X) = _
  rw [← hK0 p, show K (p, 0) = src (Sum.inl (p, 0)) from rfl, hHs]
  exact hK0 _

/-- The covering of the torus by the plane. -/
def torusPoint : C(ℝ × ℝ, Circle × Circle) :=
  ⟨fun x => (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)), by fun_prop⟩

/-- The covering of the torus is an open quotient map. -/
theorem isOpenQuotientMap_torusPoint : IsOpenQuotientMap torusPoint := by
  have h : IsOpenQuotientMap fun t : ℝ => Circle.exp (2 * Real.pi * t) := by
    have hexp : IsOpenQuotientMap Circle.exp :=
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    exact hexp.comp (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenQuotientMap
  exact h.prodMap h

/-- Two points of the plane have one image in the torus when they differ by the lattice. -/
theorem torusPoint_eq_iff (x y : ℝ × ℝ) :
    torusPoint x = torusPoint y ↔ ∃ q, x = y + latticePoint q := by
  have h : ∀ a b : ℝ, Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) ↔
      ∃ k : ℤ, a = b + k := fun a b => by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun k => ?_
    rw [show 2 * Real.pi * b + k * (2 * Real.pi) = 2 * Real.pi * (b + k) by ring]
    exact mul_right_inj' (by positivity)
  simp only [torusPoint, ContinuousMap.coe_mk, Prod.mk.injEq, h]
  constructor
  · rintro ⟨⟨k, hk⟩, l, hl⟩
    exact ⟨(k, l), Prod.ext hk hl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.1, rfl⟩, q.2, rfl⟩

/-- A homeomorphism of the plane that commutes with the lattice descends to the torus, and there it
is isotopic to the identity. -/
theorem exists_isotopicThrough_one_of_commute (G : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hG : ∀ x q, G (x + latticePoint q) = G x + latticePoint q) :
    ∃ g : Circle × Circle ≃ₜ Circle × Circle,
      (∀ x, g (torusPoint x) = torusPoint (G x)) ∧ Homeomorph.IsotopicThrough ⊤ g 1 := by
  have hG' : ∀ x q, G.symm (x + latticePoint q) = G.symm x + latticePoint q := fun x q => by
    rw [Homeomorph.symm_apply_eq, hG, Homeomorph.apply_symm_apply]
  have hq := isOpenQuotientMap_torusPoint.isQuotientMap
  have hfac : ∀ K : C(ℝ × ℝ, ℝ × ℝ), (∀ x q, K (x + latticePoint q) = K x + latticePoint q) →
      Function.FactorsThrough (torusPoint.comp K) torusPoint := fun K hK x y h => by
    obtain ⟨q, rfl⟩ := (torusPoint_eq_iff x y).1 h
    exact (torusPoint_eq_iff _ _).2 ⟨q, hK y q⟩
  let f : C(Circle × Circle, Circle × Circle) :=
    hq.lift (torusPoint.comp G) (hfac G hG)
  let f' : C(Circle × Circle, Circle × Circle) :=
    hq.lift (torusPoint.comp G.symm) (hfac G.symm hG')
  have hf : ∀ x, f (torusPoint x) = torusPoint (G x) := fun x =>
    DFunLike.congr_fun (hq.lift_comp (torusPoint.comp G) (hfac G hG)) x
  have hf' : ∀ x, f' (torusPoint x) = torusPoint (G.symm x) := fun x =>
    DFunLike.congr_fun (hq.lift_comp (torusPoint.comp G.symm) (hfac G.symm hG')) x
  let g : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := f
      invFun := f'
      left_inv := fun z => by
        obtain ⟨x, rfl⟩ := hq.surjective z
        rw [hf, hf', Homeomorph.symm_apply_apply]
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ := hq.surjective z
        rw [hf', hf, Homeomorph.apply_symm_apply]
      continuous_toFun := f.continuous
      continuous_invFun := f'.continuous }
  -- the straight homotopy in the plane
  let Q : C(I × (ℝ × ℝ), I × (Circle × Circle)) := (ContinuousMap.id I).prodMap torusPoint
  have hQ : IsQuotientMap Q :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_torusPoint).isQuotientMap
  let L : C(I × (ℝ × ℝ), Circle × Circle) :=
    ⟨fun y => torusPoint (G y.2 + (y.1 : ℝ) • (y.2 - G y.2)), hq.continuous.comp (by fun_prop)⟩
  have hL : Function.FactorsThrough L Q := by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    obtain ⟨rfl : s = t, hxy⟩ := Prod.mk_inj.1 h
    obtain ⟨q, rfl⟩ := (torusPoint_eq_iff x y).1 hxy
    refine (torusPoint_eq_iff _ _).2 ⟨q, ?_⟩
    simp only [hG, add_sub_add_right_eq_sub]
    abel
  have hhom : (g : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toContinuousMap := hQ.lift L hL, map_zero_left := fun z => ?_,
              map_one_left := fun z => ?_ }⟩ <;> obtain ⟨x, rfl⟩ := hq.surjective z
    · exact (DFunLike.congr_fun (hQ.lift_comp L hL) (0, x)).trans (by simp [L, g, hf])
    · exact (DFunLike.congr_fun (hQ.lift_comp L hL) (1, x)).trans (by simp [L])
  have hT : Surface.IsOfType (Circle × Circle) 1 0 0 :=
    Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard
  obtain ⟨p, hp⟩ := Canon.exists_mulEquiv_of_homotopic hhom (x := (1, 1)) rfl rfl
  refine ⟨g, hf, hT.isotopicThrough_one_of_conj le_rfl g p 1 fun a => ?_⟩
  have hm : ∀ F : C(Circle × Circle, Circle × Circle),
      FundamentalGroup.mapOfEq F (rfl : F (1, 1) = F (1, 1)) a =
        FundamentalGroup.map F (1, 1) a := fun F =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have h' := hp a
  rw [hm, hm] at h'
  simp only [map_one, MulAut.one_apply]
  exact h'.trans (Canon.fundamentalGroup_map_id a)

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ₀ : ℝ × ℝ → M}
  {H H' : ℝ × ℝ ≃ₜ ℝ × ℝ}

/-- **Parametrisations that move the lattice alike are carried to each other by a homeomorphism of
the manifold.** -/
theorem exists_homeomorph_comp_torusChange (hb : IsBorderedStructure bd (φ₀ ∘ H))
    (hH : IsTorusChange H) (hH' : IsTorusChange H')
    (e : ∀ q, H (latticePoint q) = H' (latticePoint q)) :
    IsBorderedStructure bd (φ₀ ∘ H') ∧ ∃ Ψ : M ≃ₜ M, ∀ x, Ψ (φ₀ (H x)) = φ₀ (H' x) := by
  have := hb.compactSpace
  have hM := hb.isTopologicalManifold
  have := hM.t2Space
  let G : ℝ × ℝ ≃ₜ ℝ × ℝ := H'.trans H.symm
  have hG : ∀ x q, G (x + latticePoint q) = G x + latticePoint q := fun x q => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_eq,
      PuncturedTorus.torusChange_add hH', PuncturedTorus.torusChange_add hH, e,
      Homeomorph.apply_symm_apply]
  have hHG : ∀ x, φ₀ (H' x) = (φ₀ ∘ H) (G x) := fun x => by simp [G]
  refine ⟨{ hb with
      continuous := (hb.continuous.comp G.continuous).congr fun x => (hHG x).symm
      range_eq := ?_
      apply_eq_iff := fun x y => ?_ }, ?_⟩
  · rw [show φ₀ ∘ H' = (φ₀ ∘ H) ∘ G from funext hHG, G.surjective.range_comp, hb.range_eq]
  · rw [Function.comp_apply, Function.comp_apply, hHG, hHG, hb.apply_eq_iff]
    constructor <;> rintro ⟨i, j, h⟩ <;> refine ⟨i, j, ?_⟩
    · exact G.injective (h.trans (hG y (i, j)).symm)
    · exact h ▸ hG y (i, j)
  -- the boundary as a torus
  have hP := isOpenQuotientMap_torusPoint.isQuotientMap
  have hmem : ∀ x, (φ₀ ∘ H) x ∈ boundary 3 M := fun x =>
    hb.boundary_eq.symm ▸ hb.range_eq ▸ mem_range_self x
  let b : C(ℝ × ℝ, boundary 3 M) := ⟨_, hb.continuous.subtype_mk hmem⟩
  have hfac : Function.FactorsThrough b torusPoint := fun x y h => by
    obtain ⟨q, hq⟩ := (torusPoint_eq_iff x y).1 h
    exact Subtype.ext ((hb.apply_eq_iff x y).2 ⟨q.1, q.2, hq⟩)
  let j : C(Circle × Circle, boundary 3 M) := hP.lift b hfac
  have hj : ∀ x, (j (torusPoint x) : M) = φ₀ (H x) := fun x =>
    congrArg Subtype.val (DFunLike.congr_fun (hP.lift_comp b hfac) x)
  have hbij : Function.Bijective j := by
    refine ⟨fun a b h => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := hP.surjective a
      obtain ⟨y, rfl⟩ := hP.surjective b
      obtain ⟨i, k, hik⟩ := (hb.apply_eq_iff x y).1
        ((hj x).symm.trans ((congrArg Subtype.val h).trans (hj y)))
      exact (torusPoint_eq_iff x y).2 ⟨(i, k), hik⟩
    · obtain ⟨x, hx⟩ : (z : M) ∈ range (φ₀ ∘ H) := by
        rw [hb.range_eq, ← hb.boundary_eq]
        exact z.2
      exact ⟨torusPoint x, Subtype.ext ((hj x).trans hx)⟩
  let eT : Circle × Circle ≃ₜ boundary 3 M :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hbij) j.continuous
  -- the isotopy and its extension
  obtain ⟨g, hg, hiso⟩ := exists_isotopicThrough_one_of_commute G hG
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hiso
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_boundaryIsotopy hM eT
    (F.comp ⟨Prod.swap, continuous_swap⟩)
    (fun t => by
      obtain ⟨k, -, hk⟩ := hF t
      rw [show (fun p => F.comp ⟨Prod.swap, continuous_swap⟩ (p, t)) = k from
        funext fun p => (hk p).symm]
      exact k.bijective)
    (fun p => hF1 p)
  refine ⟨Ψ, fun x => ?_⟩
  have h0 : Ψ (φ₀ (H x)) = j (F (0, torusPoint x)) := hj x ▸ hΨ (torusPoint x)
  rw [h0, hF0, hg, hj, hHG]
  rfl

variable [T2Space M]

/-- **`CFD` is kept by a change to an isotopic parametrisation.** -/
theorem isCFD_comp_torusChange {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    (hH : IsTorusChange H) (hH' : IsTorusChange H')
    (e : ∀ q, H (latticePoint q) = H' (latticePoint q)) (h : IsCFD bd (φ₀ ∘ H) N) :
    IsCFD bd (φ₀ ∘ H') N := by
  obtain ⟨hb', Ψ, hΨ⟩ := exists_homeomorph_comp_torusChange h.1 hH hH' e
  exact DiagramTransport.isCFD_of_homeomorph Ψ hb' hΨ h

/-- **The immersed curve invariant**, from the existence, uniqueness and extendability of `CFD` in
each parametrisation and its behaviour under a twist. -/
theorem exists_immersedCurveInvariant_of_unique
    (hex : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N)
    (huniq : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n n' : ℕ) (N : TypeD (Fin n))
      (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N → IsCFD bd (φ₀ ∘ H) N' →
        N.IsHomotopyEquivalent N')
    (hext : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N → N.IsExtendable)
    (htwist : ∀ (φ : ℝ × ℝ → M) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd φ N →
          IsCFD bd (φ ∘ T.symm) N' → N'.IsHomotopyEquivalent (CurveTwist.twist N)) :
    (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N) ∧
    (∃ (r : ℕ) (C : Fin r → DecoratedCurve),
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsCFD bd (φ₀ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsCFD bd (φ₀ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)}) ∧
    ∀ (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve),
      (∀ c, IsReducedCollection fun _ : Fin 1 => C₁ c) → (∀ c, (C₁ c).IsImage id (C₁ c)) →
      ∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve) (f : Fin r₁ → Fin r₂),
        IsReducedCollection C₂ ∧ (∀ b, (C₂ b).IsImage id (C₂ b)) ∧ Function.Surjective f ∧
        (∀ b, DecoratedCurve.IsDirectSum (fun c : {c // f c = b} => C₁ c) (C₂ b)) ∧
        ∀ (H : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
          (IsTypeDOfCurves N C₁ H ↔ IsTypeDOfCurves N C₂ H) :=
  exists_immersedCurveInvariant_of_twist hex
    (fun _ H' hH hH' e n n' N N' hN hN' =>
      huniq H' hH' n n' N N' (isCFD_comp_torusChange hH hH' e hN) hN')
    hext htwist

end BorderedFloer
