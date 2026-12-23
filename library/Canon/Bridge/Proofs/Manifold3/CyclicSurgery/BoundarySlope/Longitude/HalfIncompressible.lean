/-
Two halves with a class that is constant on each are boundary incompressible.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CircleHalves

/-!
# Halves that are boundary incompressible

Let the surface of a split fall into two injective halves with a circle in each, and let a map to
the circle be constant on each half but have no real lift on the torus.  An arc of a half that is
homotopic into the torus winds there along the circle only, so it is homotopic in the half into
the circle.

## Main results

* `CyclicSurgery.Split.CircleHalves.torus_mem_iff`: where the torus meets a half.
* `CyclicSurgery.Split.CircleHalves.isBoundaryIncompressibleRel_of_constant`
-/

open Set Function Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split.CircleHalves

/-- The winding number of the image of a loop under a map to the circle. -/
private def windingHom {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) (x : X) :
    FundamentalGroup X x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (f x)).toMonoidHom.comp (FundamentalGroup.map f x)

private theorem windingHom_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(Y, Circle)) (f : C(X, Y)) (x : X) (α : FundamentalGroup X x) :
    windingHom (r.comp f) x α = windingHom r (f x) (FundamentalGroup.map f x α) := by
  have e : FundamentalGroup.map (r.comp f) x α =
      FundamentalGroup.map r (f x) (FundamentalGroup.map f x α) := by
    induction α using Path.Homotopic.Quotient.ind with | mk p => rfl
  exact congrArg (Circle.fundamentalGroupEquiv (r (f x))) e

private theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := by
  first
  | exact Circle.isAddQuotientCoveringMap_exp.isCoveringMap
  | exact Circle.isCoveringMap_exp

/-- Two real lifts of one map differ by a constant. -/
private theorem lift_sub_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, Circle.exp (f x) = Circle.exp (g x))
    (x y : X) : f x - g x = f y - g y := by
  have e : f = fun z => g z + (f x - g x) :=
    isCoveringMap_circleExp.eq_of_comp_eq hf (hg.add continuous_const)
      (funext fun z => by simp [Circle.exp_add, Circle.exp_sub, hfg]) x
      (add_sub_cancel (g x) (f x)).symm
  have e' : f y = g y + (f x - g x) := congrFun e y
  linarith

/-- A map from the plane to the circle has a real lift. -/
private theorem exists_lift_plane (f : C(ℝ × ℝ, Circle)) :
    ∃ θ : C(ℝ × ℝ, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    isCoveringMap_circleExp.existsUnique_continuousMap_lifts f 0 t ht
  exact ⟨θ, fun x => congrFun hθ x⟩

/-- A real lift of a trivial loop is closed. -/
private theorem lift_eq_of_homotopic_refl {x : Circle} {p : Path x x}
    (hp : p.Homotopic (Path.refl x)) {L : I → ℝ} (hL : Continuous L)
    (hLp : ∀ t, Circle.exp (L t) = p t) : L 0 = L 1 := by
  obtain ⟨H⟩ := hp
  obtain ⟨Θ, hΘ⟩ := exists_lift_plane
    ⟨fun z => H (projIcc (0 : ℝ) 1 zero_le_one z.1, projIcc (0 : ℝ) 1 zero_le_one z.2),
      (map_continuous H).comp ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))⟩
  have hK : ∀ s t : I, Circle.exp (Θ (s, t)) = H (s, t) := fun s t => by
    refine (hΘ _).trans ?_
    show H (projIcc (0 : ℝ) 1 zero_le_one s, projIcc (0 : ℝ) 1 zero_le_one t) = _
    rw [projIcc_val, projIcc_val]
  have hc : ∀ k : I → ℝ, Continuous k → (∀ t, Circle.exp (k t) = x) → k 0 = k 1 :=
    fun k hk e => by
      have e' : k 0 - k 0 = k 1 - k 0 :=
        lift_sub_eq (g := fun _ => k 0) hk continuous_const
          (fun t => (e t).trans (e 0).symm) 0 1
      linarith
  have h1 := hc (fun s : I => Θ (s, (0 : I))) (by fun_prop)
    (fun s => (hK s 0).trans (Path.Homotopy.source H s))
  have h2 := hc (fun s : I => Θ (s, (1 : I))) (by fun_prop)
    (fun s => (hK s 1).trans (Path.Homotopy.target H s))
  have h3 := hc (fun t : I => Θ ((1 : I), t)) (by fun_prop)
    (fun t => (hK 1 t).trans (ContinuousMap.HomotopyWith.apply_one H t))
  have h4 := lift_sub_eq (f := fun t : I => Θ ((0 : I), t)) (g := L) (by fun_prop) hL
    (fun t => (hK 0 t).trans
      ((ContinuousMap.HomotopyWith.apply_zero H t).trans (hLp t).symm)) 0 1
  linarith

/-- A map from the torus to the circle that winds along no loop has a real lift. -/
private theorem exists_lift_torus (F : C(Circle × Circle, Circle)) (q : Circle × Circle)
    (hF : windingHom F q = 1) :
    ∃ θ : C(Circle × Circle, ℝ), ∀ z, Circle.exp (θ z) = F z := by
  let E : C(ℝ × ℝ, Circle × Circle) :=
    ⟨fun z => (Circle.exp z.1, Circle.exp z.2), by fun_prop⟩
  have hE : Surjective E := fun z => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective z.1
    obtain ⟨t, ht⟩ := Circle.exp_surjective z.2
    exact ⟨(s, t), Prod.ext hs ht⟩
  have hopen : IsOpenMap Circle.exp := isCoveringMap_circleExp.isLocalHomeomorph.isOpenMap
  have hEo : IsOpenMap E := hopen.prodMap hopen
  have hquot : IsQuotientMap E := hEo.isQuotientMap E.continuous hE
  obtain ⟨θ, hθ⟩ := exists_lift_plane (F.comp E)
  have key : ∀ z z', E z = E z' → θ z = θ z' := by
    intro z z' hz
    have e1 : Circle.exp z.1 = Circle.exp z'.1 := congrArg Prod.fst hz
    have e2 : Circle.exp z.2 = Circle.exp z'.2 := congrArg Prod.snd hz
    have hper : ∀ x, E (x + (z' - z)) = E x := fun x => Prod.ext
      (show Circle.exp (x.1 + (z'.1 - z.1)) = Circle.exp x.1 by
        rw [Circle.exp_add, Circle.exp_sub, e1, div_self', mul_one])
      (show Circle.exp (x.2 + (z'.2 - z.2)) = Circle.exp x.2 by
        rw [Circle.exp_add, Circle.exp_sub, e2, div_self', mul_one])
    obtain ⟨z₀, rfl⟩ := hE q
    let p : Path (E z₀) (E z₀) :=
      { toFun := fun t => E (z₀ + (t : ℝ) • (z' - z))
        continuous_toFun := E.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simpa using hper z₀ }
    have h0 : Circle.fundamentalGroupEquiv (F (E z₀))
        (FundamentalGroup.map F (E z₀) (FundamentalGroup.fromPath (qmk p))) = 1 :=
      DFunLike.congr_fun hF (FundamentalGroup.fromPath (qmk p))
    have h1 : FundamentalGroup.map F (E z₀) (FundamentalGroup.fromPath (qmk p)) = 1 :=
      (Circle.fundamentalGroupEquiv (F (E z₀))).injective (h0.trans (map_one _).symm)
    have h2 : qmk (p.map F.continuous) = qmk (Path.refl (F (E z₀))) := h1
    have h3 := lift_eq_of_homotopic_refl (Path.Homotopic.Quotient.eq.1 h2)
      (L := fun t => θ (z₀ + (t : ℝ) • (z' - z))) (θ.continuous.comp (by fun_prop))
      (fun t => hθ (z₀ + (t : ℝ) • (z' - z)))
    have h4 : θ z₀ = θ (z₀ + (z' - z)) := by simpa using h3
    have h5 : θ (z + (z' - z)) - θ z = θ (z₀ + (z' - z)) - θ z₀ :=
      lift_sub_eq (f := fun x => θ (x + (z' - z))) (g := θ)
        (θ.continuous.comp (by fun_prop)) θ.continuous
        (fun x => (hθ (x + (z' - z))).trans ((congrArg F (hper x)).trans (hθ x).symm)) z z₀
    rw [add_sub_cancel, ← h4, sub_self] at h5
    exact (sub_eq_zero.1 h5).symm
  refine ⟨⟨fun y => θ (surjInv hE y), hquot.continuous_iff.2 ?_⟩, fun y => ?_⟩
  · exact θ.continuous.congr fun x => key _ _ (surjInv_eq hE (E x)).symm
  · exact (hθ (surjInv hE y)).trans (congrArg F (surjInv_eq hE y))

variable {M : Type} [TopologicalSpace M] {S : Split M} {Fa Fb : Set M} {a b : ℕ}
  (h : S.CircleHalves Fa Fb a b)

/-- A path in a product runs along the second factor and then along the first. -/
theorem _root_.Path.homotopic_vertical_trans_horizontal {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {u v : X} {w w' : Y} (p : Path (u, w) (v, w')) :
    p.Homotopic (((Path.refl u).prod (p.map continuous_snd)).trans
      ((p.map continuous_fst).prod (Path.refl w'))) := by
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.trans_prod_eq_prod_trans, ← Path.Homotopic.prod_lift,
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.refl_trans _),
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_refl _), Path.Homotopic.prod_lift]
  exact congrArg qmk (Path.ext (funext fun _ => rfl))

include h

/-- The torus meets a half in its circle. -/
theorem torus_mem_iff (q : Circle × Circle) :
    S.torus q ∈ Fa ↔ q.2 = Circle.exp (π * a / S.num) := by
  constructor
  · intro hq
    obtain ⟨u, z⟩ := q
    have hs : ((z : ℂ) ^ S.num).im = 0 := by
      obtain ⟨h1, h2⟩ := h.subset_left hq
      exact le_antisymm ((S.collar_mem_pieceOne ((u, z), 0)).1 h1)
        ((S.collar_mem_pieceTwo ((u, z), 0)).1 h2)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [h.num_eq, pow_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_eq_zero_iff] at hs
    obtain ⟨n, rfl⟩ := hs
    obtain ⟨k, hk, e⟩ : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧
        Circle.exp ((n : ℝ) * π) = Circle.exp (π * k / S.num) := by
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · refine ⟨2, .inr rfl, Circle.exp_eq_exp.2 ⟨m - 1, ?_⟩⟩
        rw [h.num_eq]
        push_cast
        ring
      · refine ⟨1, .inl rfl, Circle.exp_eq_exp.2 ⟨m, ?_⟩⟩
        rw [h.num_eq]
        push_cast
        ring
    have hmem : S.circle k u ∈ Fa := by
      show S.torus (u, _) ∈ Fa
      rw [← e]
      exact hq
    obtain rfl : k = a := by
      by_contra hne
      have : k = b := by rcases h.ends with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact disjoint_left.1 h.disjoint hmem (this ▸ h.circle_right u)
    exact e
  · rintro hq
    obtain ⟨u, z⟩ := q
    obtain rfl : z = _ := hq
    exact h.circle_left u

/-- An arc of the first half that is homotopic into the torus is homotopic in it into the
circle, if a map constant on the half has no lift on the torus. -/
theorem exists_boundary_path [T2Space M]
    (ha : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fa, M)) y))
    (g : C(M, Circle)) {c : Circle} (hg : ∀ y ∈ Fa, g y = c)
    (hwind : ¬ ∃ θ : C(Circle × Circle, ℝ), ∀ q, Circle.exp (θ q) = g (S.torus q))
    {x y : S.surface} (α : Path x y) (hα : ∀ t, (α t : M) ∈ Fa) (hx : (x : M) ∈ range S.torus)
    (hy : (y : M) ∈ range S.torus) {β : Path (x : M) y} (hβ : range β ⊆ range S.torus)
    (hhom : (α.map continuous_subtype_val).Homotopic β) :
    ∃ β' : Path x y, (∀ t, (β' t : M) ∈ range S.torus) ∧ α.Homotopic β' := by
  have hτ : IsEmbedding S.torus :=
    S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  set w := Circle.exp (π * a / S.num) with hw
  obtain ⟨_, hxs⟩ := x
  obtain ⟨_, hys⟩ := y
  obtain ⟨⟨u, z⟩, rfl⟩ := hx
  obtain ⟨⟨v, z'⟩, rfl⟩ := hy
  obtain rfl : z = w := (h.torus_mem_iff (u, z)).1 (by simpa [α.source] using hα 0)
  obtain rfl : z' = w := (h.torus_mem_iff (v, z')).1 (by simpa [α.target] using hα 1)
  -- the arc on the torus
  let e := hτ.toHomeomorph
  have he : ∀ t, S.torus (e.symm ⟨β t, hβ ⟨t, rfl⟩⟩) = β t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨β t, hβ ⟨t, rfl⟩⟩)
  let β₀ : Path (u, w) (v, w) :=
    { toFun := fun t => e.symm ⟨β t, hβ ⟨t, rfl⟩⟩
      continuous_toFun := e.symm.continuous.comp (β.continuous.subtype_mk _)
      source' := hτ.injective ((he 0).trans β.source)
      target' := hτ.injective ((he 1).trans β.target) }
  let F : C(Circle × Circle, Circle) := g.comp S.torus
  have hF : ∀ s, F (s, w) = c := fun s => hg _ (h.circle_left s)
  -- its horizontal and vertical parts in the values of the map
  let H : Path (F (u, w)) (F (v, w)) := (Path.refl c).cast (hF u) (hF v)
  have hhor : ((β₀.map continuous_fst).prod (Path.refl w)).map F.continuous = H :=
    Path.ext (funext fun t => hF _)
  have hH : (qmk β₀).map F = qmk H := by
    have h1 : (α.map continuous_subtype_val).map g.continuous = H :=
      Path.ext (funext fun t => hg _ (hα t))
    rw [← h1]
    refine Path.Homotopic.Quotient.eq.2 ?_
    show (β₀.map F.continuous).Homotopic _
    rw [show β₀.map F.continuous = β.map g.continuous from
      Path.ext (funext fun t => congrArg g (he t))]
    exact (hhom.map g).symm
  have hsplit : qmk β₀ = (qmk ((Path.refl u).prod (β₀.map continuous_snd))).trans
      (qmk ((β₀.map continuous_fst).prod (Path.refl w))) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 β₀.homotopic_vertical_trans_horizontal
  have hvert : (qmk ((Path.refl u).prod (β₀.map continuous_snd))).map F =
      Path.Homotopic.Quotient.refl _ := by
    set A := (qmk ((Path.refl u).prod (β₀.map continuous_snd))).map F
    have hAH : A.trans (qmk H) = qmk H := by
      refine Eq.trans ?_ hH
      rw [hsplit, ← hhor]
      simp only [A, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
        Path.map_trans]
    calc A = A.trans ((qmk H).trans (qmk H).symm) := by
          rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
      _ = _ := by rw [← Path.Homotopic.Quotient.trans_assoc, hAH,
          Path.Homotopic.Quotient.trans_symm]
  -- so the vertical part is trivial
  let i : C(Circle, Circle × Circle) := ⟨fun s => (u, s), by fun_prop⟩
  have hv : qmk (β₀.map continuous_snd) = Path.Homotopic.Quotient.refl w := by
    let l : FundamentalGroup Circle w := FundamentalGroup.fromPath (qmk (β₀.map continuous_snd))
    show l = 1
    by_contra hl
    have hil : FundamentalGroup.map i w l =
        FundamentalGroup.fromPath (qmk ((Path.refl u).prod (β₀.map continuous_snd))) :=
      congrArg qmk (Path.ext (funext fun _ => rfl))
    have hzero : windingHom (F.comp i) w l = 1 := by
      have hv1 : FundamentalGroup.map F (u, w) (FundamentalGroup.fromPath
          (qmk ((Path.refl u).prod (β₀.map continuous_snd)))) = 1 := hvert
      rw [windingHom_map, hil]
      exact (congrArg (Circle.fundamentalGroupEquiv (F (u, w))) hv1).trans (map_one _)
    -- the map winds along no vertical loop
    have hall : windingHom (F.comp i) w = 1 := by
      let E := Circle.fundamentalGroupEquiv w
      let ψ : Multiplicative ℤ →* Multiplicative ℤ :=
        (windingHom (F.comp i) w).comp E.symm.toMonoidHom
      have hψ : ∀ k : Multiplicative ℤ, ψ k = ψ (.ofAdd 1) ^ k.toAdd := fun k => by
        conv_lhs => rw [show k = Multiplicative.ofAdd (1 : ℤ) ^ k.toAdd from
          Multiplicative.toAdd.injective (by simp)]
        rw [map_zpow]
      have hk : ψ (E l) = 1 := by simpa [ψ] using hzero
      have hk0 : (E l).toAdd ≠ 0 := fun e0 => hl (E.injective
        (Multiplicative.toAdd.injective (by simpa using e0)))
      rw [hψ] at hk
      have h1 : ψ (.ofAdd 1) = 1 := Multiplicative.toAdd.injective (by
        simpa [toAdd_zpow, hk0] using congrArg Multiplicative.toAdd hk)
      ext γ
      have := hψ (E γ)
      rw [h1, one_zpow] at this
      simpa [ψ] using this
    have hall' : windingHom F (u, w) = 1 := MonoidHom.ext fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
      have hp : FundamentalGroup.fromPath (qmk p) =
          FundamentalGroup.fromPath ((qmk ((Path.refl u).prod (p.map continuous_snd))).trans
            (qmk ((p.map continuous_fst).prod (Path.refl w)))) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact Path.Homotopic.Quotient.eq.2 p.homotopic_vertical_trans_horizontal
      have hp₁ : windingHom F (u, w)
          (FundamentalGroup.fromPath (qmk ((p.map continuous_fst).prod (Path.refl w)))) = 1 := by
        have e1 : ((p.map continuous_fst).prod (Path.refl w)).map F.continuous =
            Path.refl (F (u, w)) :=
          Path.ext (funext fun t => (hF ((p.map continuous_fst) t)).trans (hF u).symm)
        have e2 := congrArg qmk e1
        have e3 : FundamentalGroup.map F (u, w) (FundamentalGroup.fromPath
            (qmk ((p.map continuous_fst).prod (Path.refl w)))) = 1 := e2
        exact (congrArg (Circle.fundamentalGroupEquiv (F (u, w))) e3).trans (map_one _)
      have hp₂ : windingHom F (u, w)
          (FundamentalGroup.fromPath (qmk ((Path.refl u).prod (p.map continuous_snd)))) = 1 := by
        rw [show FundamentalGroup.fromPath (qmk ((Path.refl u).prod (p.map continuous_snd))) =
          FundamentalGroup.map i w (FundamentalGroup.fromPath (qmk (p.map continuous_snd))) from
          congrArg qmk (Path.ext (funext fun _ => rfl))]
        exact (windingHom_map F i w _).symm.trans (DFunLike.congr_fun hall _)
      refine (congrArg _ hp).trans ?_
      rw [show FundamentalGroup.fromPath ((qmk ((Path.refl u).prod (p.map continuous_snd))).trans
            (qmk ((p.map continuous_fst).prod (Path.refl w)))) =
          FundamentalGroup.fromPath (qmk ((p.map continuous_fst).prod (Path.refl w))) *
            FundamentalGroup.fromPath (qmk ((Path.refl u).prod (p.map continuous_snd))) from rfl,
        map_mul, hp₁, hp₂]
      rfl
    exact hwind (exists_lift_torus F (u, w) hall')
  -- the arc in the half
  let γ₀ : Path (u, w) (v, w) := (β₀.map continuous_fst).prod (Path.refl w)
  have hβγ : β₀.Homotopic γ₀ := Path.Homotopic.Quotient.eq.1 <| by
    refine hsplit.trans ?_
    rw [← Path.Homotopic.prod_lift (Path.refl u), hv,
      show Path.Homotopic.prod (qmk (Path.refl u)) (Path.Homotopic.Quotient.refl w) =
        Path.Homotopic.Quotient.refl (u, w) from rfl, Path.Homotopic.Quotient.refl_trans]
  let α' : Path (⟨S.torus (u, w), h.circle_left u⟩ : Fa) ⟨S.torus (v, w), h.circle_left v⟩ :=
    { toFun := fun t => ⟨α t, hα t⟩
      continuous_toFun := (continuous_subtype_val.comp α.continuous).subtype_mk _
      source' := Subtype.ext (show (α 0 : M) = _ by rw [α.source])
      target' := Subtype.ext (show (α 1 : M) = _ by rw [α.target]) }
  let γ' : Path (⟨S.torus (u, w), h.circle_left u⟩ : Fa) ⟨S.torus (v, w), h.circle_left v⟩ :=
    { toFun := fun t => ⟨S.torus ((β₀.map continuous_fst) t, w), h.circle_left _⟩
      continuous_toFun := (S.torus.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hαγ : α'.Homotopic γ' :=
    Canon.homotopic_of_isPi1Injective_range .subtypeVal
      (by rw [Subtype.range_coe]; exact ha) α' γ' <| by
        refine hhom.trans ?_
        rw [show β = β₀.map S.torus.continuous from Path.ext (funext fun t => (he t).symm)]
        exact hβγ.map S.torus
  refine ⟨(γ'.map (continuous_inclusion h.subset_left)).cast rfl rfl,
    fun t => ⟨((β₀.map continuous_fst) t, w), rfl⟩, ?_⟩
  exact hαγ.map ⟨Set.inclusion h.subset_left, continuous_inclusion _⟩

/-- **Halves with a class are boundary incompressible.** -/
theorem isBoundaryIncompressibleRel_of_constant [T2Space M]
    (ha : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fa, M)) y))
    (hb : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fb, M)) y))
    (g : C(M, Circle)) {ca cb : Circle} (hga : ∀ y ∈ Fa, g y = ca) (hgb : ∀ y ∈ Fb, g y = cb)
    (hwind : ¬ ∃ θ : C(Circle × Circle, ℝ), ∀ q, Circle.exp (θ q) = g (S.torus q)) :
    Manifold3.IsBoundaryIncompressibleRel (range S.torus) S.surface := by
  intro x y α hx hy ⟨β, hβ, hhom⟩
  have hpre : IsPreconnected (range fun t => (α t : M)) :=
    isPreconnected_range (continuous_subtype_val.comp α.continuous)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre Fa Fb h.isClosed_left
    h.isClosed_right ((range_subset_iff.2 fun t => (α t).2).trans h.union_eq.ge)
    (by rw [h.disjoint.inter_eq, inter_empty]) with hl | hr
  · exact h.exists_boundary_path ha g hga hwind α (fun t => hl ⟨t, rfl⟩) hx hy hβ hhom
  · exact h.symm.exists_boundary_path hb g hgb hwind α (fun t => hr ⟨t, rfl⟩) hx hy hβ hhom

end CyclicSurgery.Split.CircleHalves

end
