import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Framed curves that are graphs over a coordinate of the ambient space

A family of functions `h` of one variable gives a family of curves, the points `(x, t)` with
`t = h x`.  Where the curves run over the intervals of the direction of `t` without turning back,
they are one-dimensional bordisms, framed by a multiple of `dx`.  An open set of places `x` selects
some of their pieces.

## Main definitions and results

* `AdditionalLemmas.FramedCurves.IsCut`: the condition on `h` and on the set of places.
* `AdditionalLemmas.FramedCurves.curve`: the graph of the framed family of curves.
* `AdditionalLemmas.FramedCurves.exists_strSimplex`: it is a family of framed bordisms.
* `AdditionalLemmas.FramedCurves.tuple`: copies of the curves, with their pieces as entries of a tuple.
-/

open Bundle HigherBord
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.FramedCurves

variable {r k l : ℕ}

/-- The curves `t = h x` for `x` in `U` are cut transversally by the intervals `I`: `h` is smooth,
the places over the box are bounded, the ends of `U` do not lie over the box, and over the
intervals the curves do not turn back. -/
structure IsCut (I : IntSimplex k l) (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (U : Set ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  isOpen : IsOpen U
  bounded : ∃ R, ∀ x ∈ U, ∀ s : ExtSimplex l,
    (fun _ => h (x, s.1), s) ∈ boxFamily (fun _ : Fin 1 => I) → |x| ≤ R
  mem_of_mem_closure : ∀ x ∈ closure U, ∀ s : ExtSimplex l,
    (fun _ => h (x, s.1), s) ∈ boxFamily (fun _ : Fin 1 => I) → x ∈ U
  deriv_ne_zero : ∀ j, ∀ x ∈ U, ∀ s : ExtSimplex l, I.a j s ≤ h (x, s.1) → h (x, s.1) ≤ I.b j s →
    deriv (fun y => h (y, s.1)) x ≠ 0

/-- The graph of the family of curves `t = h x` at the point `q` of `ℝ^r`, with `x` in `U` as the
next coordinate, framed by `g dx`. -/
def curve (I : IntSimplex k l) (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (U : Set ℝ) (q : Fin r → ℝ)
    (g : ℝ) : Set (GraphInf (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 l) :=
  {z | ∃ x ∈ U, ∃ v : ℝ, z.1.1.1 = extendZero (r + 1) (Fin.snoc q x) ∧
    z.1.1.2.1 = (fun _ => h (x, z.1.1.2.2.1)) ∧ z.1.1.2 ∈ boxFamily (fun _ : Fin 1 => I) ∧
    z.1.2 = (extendZero (r + 1) (Fin.snoc 0 v),
      fun _ => deriv (fun y => h (y, z.1.1.2.2.1)) x * v) ∧
    z.2 = ⟨PUnit.unit, WithLp.toLp 2 fun _ => g * v⟩}

/-! ### The manifold -/

/-- The total space of the family of curves at the point `q`. -/
def curveSet (I : IntSimplex k l) (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (U : Set ℝ) (q : Fin r → ℝ) :
    Set (Total (r + 1) 1 l) :=
  {y | Fin.init y.1 = q ∧ y.1 (Fin.last r) ∈ U ∧ y.2.1 0 = h (y.1 (Fin.last r), y.2.2.1) ∧
    y.2 ∈ boxFamily (fun _ : Fin 1 => I)}

/-- The equations of the family of curves in the ambient space. -/
def equation (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (q : Fin r → ℝ) (e : Ambient (r + 1) 1 l) :
    Fin (r + 1 + 1) → ℝ :=
  Fin.cons (e.2.1 0 - h (e.1 (Fin.last r), e.2.2))
    (Fin.cons (∑ i, e.2.2 i - 1) fun i => e.1 i.castSucc - q i)

variable {I : IntSimplex k l} {h : ℝ × (Fin (l + 1) → ℝ) → ℝ} {U : Set ℝ} {q : Fin r → ℝ} {g : ℝ}

/-- The equations are smooth. -/
theorem contDiff_equation (hh : ContDiff ℝ ∞ h) (q : Fin r → ℝ) : ContDiff ℝ ∞ (equation h q) := by
  refine contDiff_pi.2 (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
  · exact ContDiff.sub (by fun_prop) (hh.comp (by fun_prop))
  · show ContDiff ℝ ∞ fun e : Ambient (r + 1) 1 l => ∑ i, e.2.2 i - 1
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient (r + 1) 1 l => e.1 i.castSucc - q i
    fun_prop

/-- The derivative of the equations. -/
theorem fderiv_equation (hh : ContDiff ℝ ∞ h) (q : Fin r → ℝ) (x e : Ambient (r + 1) 1 l) :
    fderiv ℝ (equation h q) x e =
      Fin.cons (e.2.1 0 - fderiv ℝ h (x.1 (Fin.last r), x.2.2) (e.1 (Fin.last r), e.2.2))
        (Fin.cons (∑ i, e.2.2 i) fun i => e.1 i.castSucc) := by
  have h1 := hasDerivAt_pi.1
    (((contDiff_equation hh q).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e)
  have h2 (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  refine funext (Fin.cases ((h1 0).unique ?_) (Fin.cases ((h1 1).unique ?_) fun i =>
    (h1 i.succ.succ).unique ?_))
  · exact (h2 (x.2.1 0) (e.2.1 0)).sub ((hh.differentiable (by simp)
      (x.1 (Fin.last r), x.2.2)).hasFDerivAt.hasLineDerivAt (e.1 (Fin.last r), e.2.2))
  · exact (HasDerivAt.fun_sum fun i _ => h2 (x.2.2 i) (e.2.2 i)).sub_const 1
  · exact (h2 (x.1 i.castSucc) (e.1 i.castSucc)).sub_const (q i)

/-- The equations cut out the family of curves. -/
theorem IsCut.isLocalEquation (hc : IsCut I h U) {x : Total (r + 1) 1 l}
    (hx : x ∈ curveSet I h U q) :
    IsLocalEquation (Total.toAmbient '' curveSet I h U q) x.toAmbient (equation h q) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box (r + 1) fun _ : Fin 1 => I
  refine ⟨contDiff_equation hc.contDiff q, fun y => ?_, W ∩ {e | e.1 (Fin.last r) ∈ U},
    hWo.inter (hc.isOpen.preimage (by fun_prop)), ⟨(hW x).2 hx.2.2.2, hx.2.1⟩, Set.ext fun e => ?_⟩
  · refine ⟨(Fin.snoc (fun i => y i.succ.succ) 0, fun _ => y 0 +
      fderiv ℝ h (x.toAmbient.1 (Fin.last r), x.toAmbient.2.2) (0, Pi.single 0 (y 1)),
        Pi.single 0 (y 1)), ?_⟩
    rw [fderiv_equation hc.contDiff]
    refine funext (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;> simp
  · refine and_congr_left fun ⟨heW, heU⟩ => ⟨?_, fun he => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      refine funext (Fin.cases (sub_eq_zero.2 hy.2.2.1) (Fin.cases (sub_eq_zero.2 y.2.2.2)
        fun i => sub_eq_zero.2 (congrFun hy.1 i)))
    · have h0 := sub_eq_zero.1 (congrFun he 0)
      have h1 := sub_eq_zero.1 (congrFun he 1)
      let z : Total (r + 1) 1 l := (e.1, e.2.1, ⟨e.2.2, h1⟩)
      exact ⟨z, ⟨funext fun i => sub_eq_zero.1 (congrFun he i.succ.succ), heU, h0, (hW z).1 heW⟩,
        rfl⟩

/-- The derivative of `h` in terms of the slope of the curve. -/
theorem IsCut.fderiv_apply (hc : IsCut I h U) (x : ℝ) (s : Fin (l + 1) → ℝ) (v : ℝ)
    (w : Fin (l + 1) → ℝ) :
    fderiv ℝ h (x, s) (v, w) = deriv (fun y => h (y, s)) x * v + fderiv ℝ h (x, s) (0, w) := by
  have h1 : HasDerivAt (fun y => h (y, s)) (fderiv ℝ h (x, s) (1, 0)) x :=
    ((hc.contDiff.differentiable (by simp) (x, s)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x s)))
  have h2 : ((v, w) : ℝ × (Fin (l + 1) → ℝ)) = v • (1, 0) + (0, w) := by simp
  rw [h2, map_add, map_smul, h1.deriv, smul_eq_mul, mul_comm]

/-- The family of curves as a family of bordisms. -/
def IsCut.simplex (hc : IsCut I h U) (q : Fin r → ℝ) :
    PBordSimplex (r + 1) 1 1 (fun _ => k) l :=
  have he (x : Total (r + 1) 1 l) (hx : x.2.1 0 = h (x.1 (Fin.last r), x.2.2.1)) :
      x.2 = (fun _ => h (x.1 (Fin.last r), x.2.2.1), x.2.2) :=
    Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i, hx]) rfl
  have hb : Bornology.IsBounded (Prod.fst '' curveSet I h U q) := by
    obtain ⟨R, hR⟩ := hc.bounded
    refine isBounded_iff_forall_norm_le.2 ⟨max R ‖q‖, ?_⟩
    rintro _ ⟨x, ⟨rfl, hx, ht, hbox⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).2
      (Fin.lastCases (le_max_of_le_left (hR _ hx x.2.2 (he x ht ▸ hbox))) fun i => ?_)
    exact le_max_of_le_right (norm_le_pi_norm (Fin.init x.1) i)
  have hcl : ∀ x ∈ closure (curveSet I h U q), x.2 ∈ boxFamily (fun _ : Fin 1 => I) →
      x ∈ curveSet I h U q := fun x hx hbox => by
    have hcont : Continuous fun y : Total (r + 1) 1 l => h (y.1 (Fin.last r), y.2.2.1) :=
      hc.contDiff.continuous.comp (by fun_prop)
    have h1 : Fin.init x.1 = q := closure_minimal (fun y hy => hy.1)
      (isClosed_eq (f := fun y : Total (r + 1) 1 l => Fin.init y.1) (by fun_prop)
        continuous_const) hx
    have h2 : x.2.1 0 = h (x.1 (Fin.last r), x.2.2.1) := closure_minimal (fun y hy => hy.2.2.1)
      (isClosed_eq (f := fun y : Total (r + 1) 1 l => y.2.1 0) (by fun_prop) hcont) hx
    have h3 : x.1 (Fin.last r) ∈ closure U :=
      map_mem_closure (f := fun y : Total (r + 1) 1 l => y.1 (Fin.last r)) (by fun_prop) hx
        fun y hy => hy.2.1
    exact ⟨h1, hc.mem_of_mem_closure _ h3 x.2.2 (he x h2 ▸ hbox), h2, hbox⟩
  { I := fun _ => I
    M := curveSet I h U q
    subset_box := fun _ hx => hx.2.2.2
    isBounded := hb
    isClosed := hcl
    proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hb hcl hK hKc
    submersion := fun x hx => by
      refine ⟨⟨x, hx, rfl⟩, r + 1 + 1, equation h q, ?_, hc.isLocalEquation hx,
        fun e he => (hc.isLocalEquation hx).simplexProj_mem hx he, fun w hw =>
          ⟨(0, fun _ => fderiv ℝ h (x.1 (Fin.last r), x.2.2.1) (0, w), w), ?_, rfl⟩⟩
      · rw [finrank_ambient]
        ring
      · rw [fderiv_equation hc.contDiff]
        exact funext (Fin.cases (sub_self _) (Fin.cases ((mem_simplexDirection w).1 hw)
          fun i => rfl))
    cut_submersive := fun i j x hx h1 h2 => by
      obtain rfl := Fin.fin_one_eq_zero i
      have h3 := hc.deriv_ne_zero j _ hx.2.1 x.2.2 (hx.2.2.1 ▸ h1) (hx.2.2.1 ▸ h2)
      refine ⟨⟨x, hx, rfl⟩, r + 1 + 1, equation h q, ?_, hc.isLocalEquation hx,
        fun e he => (hc.isLocalEquation hx).cutProj_mem hx 0 he, fun w hw => ?_⟩
      · rw [finrank_ambient]
        ring
      · refine ⟨(Fin.snoc 0 ((w.1 ⟨0, le_rfl⟩ - fderiv ℝ h (x.1 (Fin.last r), x.2.2.1) (0, w.2)) /
          deriv (fun y => h (y, x.2.2.1)) (x.1 (Fin.last r))), fun _ => w.1 ⟨0, le_rfl⟩, w.2), ?_,
            Prod.ext (funext fun m => congrArg w.1 (Subsingleton.elim _ _)) rfl⟩
        rw [fderiv_equation hc.contDiff]
        refine funext (Fin.cases ?_ (Fin.cases ((mem_simplexDirection w.2).1 hw.2) fun i => ?_))
        · simp only [Fin.cons_zero, Fin.snoc_last, Pi.zero_apply]
          refine sub_eq_zero.2 ((hc.fderiv_apply _ _ _ _).trans ?_).symm
          exact (congrArg (· + _) (mul_div_cancel₀ _ h3)).trans (sub_add_cancel _ _)
        · simp }

/-- The vertical tangent vectors of the family of curves. -/
theorem IsCut.mem_verticalSpace (hc : IsCut I h U) {x : Total (r + 1) 1 l}
    (hx : x ∈ curveSet I h U q) (u : (Fin (r + 1) → ℝ) × (Fin 1 → ℝ)) :
    u ∈ verticalSpace (curveSet I h U q) x ↔ u = (Fin.snoc 0 (u.1 (Fin.last r)),
      fun _ => deriv (fun y => h (y, x.2.2.1)) (x.1 (Fin.last r)) * u.1 (Fin.last r)) := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' curveSet I h U q := ⟨x, hx, rfl⟩
  change ((u.1, u.2, 0) : Ambient (r + 1) 1 l) ∈
    tangentSpace (Total.toAmbient '' curveSet I h U q) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (hc.isLocalEquation hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_equation hc.contDiff]
  have h1 := hc.fderiv_apply (x.1 (Fin.last r)) x.2.2.1 (u.1 (Fin.last r)) 0
  rw [show ((0, 0) : ℝ × (Fin (l + 1) → ℝ)) = 0 from rfl, map_zero, add_zero] at h1
  constructor
  · intro hu
    have h2 (i : Fin r) : u.1 i.castSucc = 0 := congrFun hu i.succ.succ
    refine Prod.ext (funext (Fin.lastCases (by simp) fun i => by simp [h2])) (funext fun i => ?_)
    rw [Fin.fin_one_eq_zero i, ← h1]
    exact sub_eq_zero.1 (congrFun hu 0)
  · intro hu
    refine funext (Fin.cases ?_ (Fin.cases (by simp) fun i => ?_))
    · exact sub_eq_zero.2 ((congrFun (congrArg Prod.snd hu) 0).trans h1.symm)
    · exact (congrFun (congrArg Prod.fst hu) i.castSucc).trans (by simp)

/-- **Framed curves are framed bordisms.**  The family of curves `t = h x` at the point `q`, framed
by `g dx`, is a family of framed bordisms. -/
theorem exists_strSimplex (hc : IsCut I h U) (q : Fin r → ℝ) (hg : g ≠ 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      (r + 1) 1 1 (fun _ => k) l, σ.I = (fun _ => I) ∧ σ.graphInf = curve I h U q g := by
  let L : (Fin (r + 1) → ℝ) × (Fin 1 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun _ => g • LinearMap.proj (Fin.last r) ∘ₗ LinearMap.fst ℝ _ _
  have hL (x : curveSet I h U q) : Function.Injective
      (L ∘ₗ (verticalSpace (curveSet I h U q) (x : Total (r + 1) 1 l)).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext ?_
    have h1 : g * u.1.1 (Fin.last r) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) hu
    have h2 := (mul_eq_zero.1 h1).resolve_left hg
    rw [(hc.mem_verticalSpace x.2 u.1).1 u.2, h2, mul_zero]
    exact Prod.ext (funext (Fin.lastCases (by simp) fun i => by simp)) rfl
  let σ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      (r + 1) 1 1 (fun _ => k) l :=
    StrSimplex.ofContinuous (hc.simplex q) (fun _ => PUnit.unit) continuous_const
      (fun x => LinearEquiv.ofBijective (L ∘ₗ Submodule.subtype _) ⟨hL x,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (((hc.simplex q).finrank_verticalSpace x.2).trans (by simp))).1 (hL x)⟩) <| by
    refine (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin 1))).continuous_iff.2
      (continuous_const.prodMk ?_)
    exact L.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨σ, rfl, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩
    have h1 := (hc.mem_verticalSpace hx u).1 hu
    refine ⟨x.1 (Fin.last r), hx.2.1, u.1 (Fin.last r), ?_, ?_, hx.2.2.2, ?_, rfl⟩
    · exact congrArg (extendZero (r + 1)) (hx.1 ▸ (Fin.snoc_init_self x.1).symm)
    · exact funext fun i => (congrArg x.2.1 (Fin.fin_one_eq_zero i)).trans hx.2.2.1
    · exact congrArg (fun w => (extendZero (r + 1) w.1, w.2)) h1
  · rintro ⟨x, hx, v, h1, h2, h3, h4, h5⟩
    have hy : ((Fin.snoc q x, z.1.1.2) : Total (r + 1) 1 l) ∈ curveSet I h U q :=
      ⟨by simp, by simpa using hx, by simpa using congrFun h2 0, h3⟩
    refine ⟨⟨((Fin.snoc q x, z.1.1.2), (Fin.snoc 0 v,
      fun _ => deriv (fun y => h (y, z.1.1.2.2.1)) x * v)), hy,
        (hc.mem_verticalSpace hy _).2 (by simp)⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext h1.symm rfl) h4.symm) (Eq.trans ?_ h5.symm)
    exact congrArg (fun w => (⟨PUnit.unit, WithLp.toLp 2 fun _ => g * w⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1)))))
        (show (Fin.snoc 0 v : Fin (r + 1) → ℝ) (Fin.last r) = v by simp)

/-! ### Structure maps -/

/-- The graph over the box of selected intervals. -/
theorem curve_inter {k' : ℕ} (f : Fin (k' + 1) →o Fin (k + 1)) :
    curve I h U q g ∩ {z | z.1.1.2 ∈ boxFamily fun _ : Fin 1 => I.reindex f} =
      curve (I.reindex f) h U q g := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, v, h1, h2, -, h3⟩, h4⟩
    exact ⟨x, hx, v, h1, h2, h4, h3⟩
  · rintro ⟨x, hx, v, h1, h2, h4, h3⟩
    exact ⟨⟨x, hx, v, h1, h2, boxFamily_reindex_subset (fun _ : Fin 1 => I) (fun _ => f) h4, h3⟩,
      h4⟩

/-- The graph over a union of sets of places. -/
theorem iUnion_curve {ι : Sort*} (V : ι → Set ℝ) :
    ⋃ β, curve I h (V β) q g = curve I h (⋃ β, V β) q g := by
  refine Set.ext fun z => ?_
  simp only [curve, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨β, x, hx, hz⟩ => ⟨x, ⟨β, hx⟩, hz⟩, fun ⟨x, ⟨β, hx⟩, hz⟩ => ⟨β, x, hx, hz⟩⟩

/-- The graph only depends on the function near the places over the box. -/
theorem curve_subset {h' : ℝ × (Fin (l + 1) → ℝ) → ℝ} {U' : Set ℝ}
    (hU : ∀ x ∈ U, ∀ s : ExtSimplex l, (fun _ => h (x, s.1), s) ∈ boxFamily (fun _ : Fin 1 => I) →
      x ∈ U' ∧ ∀ᶠ y in 𝓝 x, h (y, s.1) = h' (y, s.1)) :
    curve I h U q g ⊆ curve I h' U' q g := by
  rintro z ⟨x, hx, v, h1, h2, h3, h4, h5⟩
  obtain ⟨hx', he⟩ := hU x hx z.1.1.2.2 (h2 ▸ h3)
  refine ⟨x, hx', v, h1, h2.trans (funext fun _ => he.self_of_nhds), h3, ?_, h5⟩
  rw [h4, Filter.EventuallyEq.deriv_eq he]

/-- Families pulled back along a map of vertex sets are cut transversally. -/
theorem IsCut.spatial (hc : IsCut I h U) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    IsCut (I.spatial f) (fun p => h (p.1, ExtSimplex.pushforward f p.2)) U where
  contDiff := hc.contDiff.comp (by fun_prop)
  isOpen := hc.isOpen
  bounded := hc.bounded.imp fun _ hR x hx s hs => hR x hx (ExtSimplex.map f s) hs
  mem_of_mem_closure x hx s hs := hc.mem_of_mem_closure x hx (ExtSimplex.map f s) hs
  deriv_ne_zero j x hx s := hc.deriv_ne_zero j x hx (ExtSimplex.map f s)

/-- Selected intervals cut transversally. -/
theorem IsCut.reindex (hc : IsCut I h U) {k' : ℕ} (f : Fin (k' + 1) →o Fin (k + 1)) :
    IsCut (I.reindex f) h U where
  contDiff := hc.contDiff
  isOpen := hc.isOpen
  bounded := hc.bounded.imp fun _ hR x hx s hs =>
    hR x hx s (boxFamily_reindex_subset (fun _ : Fin 1 => I) (fun _ => f) hs)
  mem_of_mem_closure x hx s hs := hc.mem_of_mem_closure x hx s
    (boxFamily_reindex_subset (fun _ : Fin 1 => I) (fun _ => f) hs)
  deriv_ne_zero j := hc.deriv_ne_zero (f j)

/-! ### Tuples -/

/-- Families of curves at different points or over disjoint sets of places are disjoint. -/
theorem disjoint_support {V : Set ℝ} {p : Fin r → ℝ} {f : ℝ} (hd : q = p → Disjoint U V) :
    Disjoint (GraphInf.support _ _ (curve I h U q g)) (GraphInf.support _ _ (curve I h V p f)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, ⟨x, hx, -, hz, -⟩, rfl⟩ ⟨w, ⟨y, hy, -, hw, -⟩, he⟩
  have h1 : (Fin.snoc q x : Fin (r + 1) → ℝ) = Fin.snoc p y :=
    extendZero_injective _ (hz.symm.trans ((congrArg Prod.fst he).symm.trans hw))
  have h2 : x = y := by simpa using congrFun h1 (Fin.last r)
  refine Set.disjoint_left.1 (hd ?_) hx (h2 ▸ hy)
  simpa using congrArg Fin.init h1

variable {ι : Type*} [Finite ι] {m : ℕ} {V : Fin m → Set ℝ}

/-- **A tuple of framed curves.**  At the points `p i` of `ℝ^r` stand copies of the curves
`t = h x`, framed by `f i dx`.  The entries of the tuple are the pieces over disjoint sets of
places. -/
def tuple (hV : ∀ β, IsCut I h (V β)) (hd : Pairwise (Function.onFun Disjoint V))
    {p : ι → Fin r → ℝ} (hp : Function.Injective p) {f : ι → ℝ} (hf : ∀ i, f i ≠ 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 m
      (fun _ => k) l :=
  ⟨(fun _ => I, fun β => ⋃ i, curve I h (V β) (p i) (f i)), by
    refine ⟨⟨r + 1, fun β => ?_⟩, fun β β' hβ => ?_⟩
    · choose σ hσ hσ' using fun i => exists_strSimplex (hV β) (p i) (hf i)
      obtain ⟨τ, h1, h2⟩ := StrSimplex.exists_iUnion_graphInf (fun _ => I) σ hσ fun i j hij => by
        refine Disjoint.of_image (f := Total.toInf) ?_
        rw [← (σ i).image_graphInf, ← (σ j).image_graphInf, hσ', hσ']
        exact disjoint_support fun h => (hij (hp h)).elim
      exact ⟨τ, h1, h2.trans (Set.iUnion_congr hσ')⟩
    · simp only [Function.onFun, GraphInf.support, Set.image_iUnion]
      exact Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun j =>
        disjoint_support fun _ => hd hβ⟩

variable {hV : ∀ β, IsCut I h (V β)} {hd : Pairwise (Function.onFun Disjoint V)}
  {p : ι → Fin r → ℝ} {hp : Function.Injective p} {f : ι → ℝ} {hf : ∀ i, f i ≠ 0}

/-- A tuple of curves pulled back along a map of vertex sets. -/
theorem tuple_spatial {l' : ℕ} (e : Fin (l' + 1) → Fin (l + 1)) :
    (tuple hV hd hp hf).spatial e = tuple (fun β => (hV β).spatial e) hd hp hf :=
  Subtype.ext (Prod.ext rfl (funext fun _ => Set.preimage_iUnion))

/-- A tuple of curves over selected intervals. -/
theorem tuple_reindex {k' : ℕ} (e : Fin (k' + 1) →o Fin (k + 1)) :
    (tuple hV hd hp hf).reindex (fun _ => e) = tuple (fun β => (hV β).reindex e) hd hp hf :=
  Subtype.ext (Prod.ext rfl (funext fun _ => (Set.iUnion_inter _ _).trans
    (Set.iUnion_congr fun _ => curve_inter e)))

/-- Pointed maps unite the sets of places. -/
theorem tuple_gamma {m' : ℕ} (e : Fin (m + 1) → Fin (m' + 1)) {V' : Fin m' → Set ℝ}
    (hV' : ∀ j, IsCut I h (V' j)) (hd' : Pairwise (Function.onFun Disjoint V'))
    (he : ∀ j, ⋃ β, ⋃ (_ : e β.succ = j.succ), V β = V' j) :
    (tuple hV hd hp hf).gamma e = tuple hV' hd' hp hf := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  show ⋃ β, ⋃ (_ : e β.succ = j.succ), ⋃ i, curve I h (V β) (p i) (f i) =
    ⋃ i, curve I h (V' j) (p i) (f i)
  rw [← he]
  simp only [← iUnion_curve]
  ext z
  simp only [Set.mem_iUnion]
  tauto

end AdditionalLemmas.FramedCurves
