import Canon.CobordismSingularities.Link
import Canon.Lemmas.CobordismSingularities.BendStratum

/-!
# The tangent spaces and turned framings of a link

At every point a link `Y` has a tangent space of dimension `i` in the body coordinates, and its
framing is a linear isomorphism of that space plus the directions of the box from `i` on onto
`ℝ^n`.  So the framing composed with an automorphism of these directions is again a link.

## Main results

* `CobordismSingularities.Link.exists_tangent_frame`: the tangent space and the frame.
* `CobordismSingularities.Link.exists_boxTurned`: links with turned box directions.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n : ℕ}

/-- A structured simplex of which a link is the graph. -/
abbrev Link.Simplex (n i r : ℕ) : Type :=
  StrSimplex (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n
    (fun d => (morphismIndex n i d).len) 0

/-- A link is invariant under translations in the directions from `i` on, so these are tangent to
it everywhere. -/
theorem Link.mem_verticalSpace_box {i : Fin n} (Y : Link n i) {r : ℕ} (σ : Link.Simplex n i.val r)
    (hI : σ.I = Y.cell.1.1) (hG : σ.graphInf = Y.cell.1.2 (0 : Fin 1)) {x : Total r n 0}
    (hx : x ∈ σ.M) (w : Fin n → ℝ) (hw : ∀ d : Fin n, d.val < i.val → w d = 0) :
    ((0, w) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace σ.M x := by
  let V := verticalSpace σ.M x
  let u₀ : (Fin r → ℝ) × (Fin n → ℝ) := 0
  have hu₀ : u₀ ∈ V := Submodule.zero_mem _
  have mem : ∀ q : verticalBundle σ.M,
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q) ∈ Y.cell.1.2 (0 : Fin 1) :=
    fun q => hG ▸ ⟨q, rfl⟩
  have high : ∀ d : Fin n, i.val ≤ d.val →
      ((0, Pi.single d 1) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ V := by
    intro d hd
    refine single_mem_verticalSpace σ.toPBordSimplex d hx fun τ hτ => ?_
    have hbox := σ.subset_box x hx
    have hnew : ((Function.update x.2.1 d τ, x.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
        boxFamily σ.I := by
      intro d'
      rcases eq_or_ne d' d with rfl | h
      · simpa using hτ x.2.2
      · simpa [Function.update_of_ne h] using hbox d'
    have hm := Y.cylinder _ (mem ⟨(x, u₀), hx, hu₀⟩) (Function.update x.2.1 d τ)
      (fun d' hd' => Function.update_of_ne (fun h => by subst h; omega) _ _)
      (by rw [← Y.intervals_eq, ← hI]; exact hnew)
    rw [← hG] at hm
    obtain ⟨q, hq⟩ := hm
    have e : q.1.1.toInf = Total.toInf (x.1, Function.update x.2.1 d τ, x.2.2) :=
      congrArg (fun y => y.1.1) hq
    exact Total.toInf_injective e ▸ q.2.1
  have e : ((0, w) : (Fin r → ℝ) × (Fin n → ℝ)) = ∑ d, w d • (0, Pi.single d 1) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp [Prod.snd_sum, ← Pi.single_smul', Finset.univ_sum_single]
  rw [e]
  refine Submodule.sum_mem _ fun d _ => ?_
  rcases lt_or_ge d.val i.val with h | h
  · simp [hw d h]
  · exact V.smul_mem _ (high d h)

/-- The framing of a link at a point is an isomorphism of its tangent space, of dimension `i`,
and the directions of the box from `i` on with `ℝ^n`. -/
theorem Link.exists_tangent_frame {i : Fin n} (Y : Link n i)
    {z : GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0}
    (hz : z ∈ Y.cell.1.2 (0 : Fin 1)) :
    ∃ (T : Submodule ℝ (ℕ → ℝ))
      (e : (T × ({d : Fin n // i.val ≤ d.val} → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ T = i.val ∧
      ∀ (u : ℕ → ℝ) (w : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)),
        (((z.1.1, (u, w)), ⟨PUnit.unit, v⟩) :
            GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈
            Y.cell.1.2 (0 : Fin 1) ↔
          ∃ hu : u ∈ T, (∀ d : Fin n, d.val < i.val → w d = 0) ∧
            v = e (⟨u, hu⟩, fun d => w d.1) := by
  obtain ⟨r, hr⟩ := Y.cell.2.1
  obtain ⟨σ, hI, hG⟩ := hr (0 : Fin 1)
  have mem : ∀ q : verticalBundle σ.M,
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q) ∈ Y.cell.1.2 (0 : Fin 1) :=
    fun q => hG ▸ ⟨q, rfl⟩
  rw [← hG] at hz ⊢
  obtain ⟨⟨⟨x, u₀⟩, hx, hu₀⟩, rfl⟩ := hz
  let V := verticalSpace σ.M x
  have low : ∀ u ∈ V, ∀ d : Fin n, d.val < i.val → u.2 d = 0 := fun u hu d hd =>
    (Y.closed _ (mem ⟨(x, u), hx, hu⟩) d hd).2
  have hbox := fun w => Y.mem_verticalSpace_box σ hI hG hx w
  let A : Submodule ℝ (Fin r → ℝ) := V.comap (LinearMap.inl ℝ _ _)
  let ι : (Fin r → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := extendZero r
      map_add' := fun a b => funext fun p => by by_cases h : p < r <;> simp [extendZero, h]
      map_smul' := fun c a => funext fun p => by by_cases h : p < r <;> simp [extendZero, h] }
  have hι : Function.Injective ι := extendZero_injective r
  let ext : ({d : Fin n // i.val ≤ d.val} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w d => if h : i.val ≤ d.val then w ⟨d, h⟩ else 0
      map_add' := fun a b => funext fun d => by
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c a => funext fun d => by
        simp only [RingHom.id_apply, Pi.smul_apply]
        split_ifs <;> simp }
  have hext : ∀ w d, d.val < i.val → ext w d = 0 := fun w d hd =>
    dif_neg (by omega)
  let split : (A × ({d : Fin n // i.val ≤ d.val} → ℝ)) ≃ₗ[ℝ] V :=
    { toFun := fun p => ⟨(p.1.1, ext p.2), by
        have h := V.add_mem p.1.2 (hbox _ (hext p.2))
        simpa [A] using h⟩
      map_add' := fun p q => Subtype.ext (Prod.ext rfl (map_add ext p.2 q.2))
      map_smul' := fun c p => Subtype.ext (Prod.ext rfl (map_smul ext c p.2))
      invFun := fun u => (⟨u.1.1, by
        have h := V.sub_mem u.2 (hbox u.1.2 (low _ u.2))
        show ((u.1.1, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ V
        convert h using 1
        exact Prod.ext (sub_zero _).symm (sub_self _).symm⟩, fun d => u.1.2 d.1)
      left_inv := fun p => Prod.ext rfl (funext fun d => dif_pos d.2)
      right_inv := fun u => Subtype.ext (Prod.ext rfl (funext fun d => by
        show (if h : i.val ≤ d.val then u.1.2 d else 0) = u.1.2 d
        split
        · rfl
        · exact (low _ u.2 d (by omega)).symm)) }
  let fr : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := σ.triv ⟨x, hx⟩
  let eA : A ≃ₗ[ℝ] A.map ι := A.equivMapOfInjective ι hι
  refine ⟨A.map ι, ((eA.symm.prodCongr (LinearEquiv.refl ℝ _)).trans split).trans fr, ?_,
    fun u w v => ⟨?_, ?_⟩⟩
  · have h1 : Module.finrank ℝ (A × ({d : Fin n // i.val ≤ d.val} → ℝ)) = n := by
      rw [(split.trans fr).finrank_eq, finrank_euclideanSpace_fin]
    have h2 : Fintype.card {d : Fin n // i.val ≤ d.val} = n - i.val := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun d : Fin n => i.val ≤ d.val) =
        Finset.Ici i from Finset.ext fun d =>
          (Finset.mem_filter_univ d).trans (Finset.mem_Ici (a := i) (x := d)).symm, Fin.card_Ici]
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, h2] at h1
    rw [← eA.finrank_eq]
    have := i.isLt
    omega
  · rintro ⟨⟨⟨y, a, w'⟩, hy, hv⟩, hq⟩
    obtain rfl : y = x := Total.toInf_injective (congrArg (fun y => y.1.1) hq :)
    obtain rfl : extendZero r a = u := congrArg (fun y => y.1.2.1) hq
    obtain rfl : w' = w := congrArg (fun y => y.1.2.2) hq
    have ha : a ∈ A := by
      have h := V.sub_mem hv (hbox w' (low _ hv))
      simpa [A] using h
    refine ⟨⟨a, ha, rfl⟩, low _ hv, ?_⟩
    have e1 : v = fr ⟨(a, w'), hv⟩ := (congrArg (fun y => y.2.snd) hq :).symm
    rw [e1]
    show fr _ = fr (split (eA.symm ⟨ι a, _⟩, fun d => w' d.1))
    rw [show eA.symm ⟨ι a, ⟨a, ha, rfl⟩⟩ = ⟨a, ha⟩ from eA.symm_apply_eq.2 (Subtype.ext rfl)]
    exact congrArg fr (split.apply_symm_apply ⟨(a, w'), hv⟩).symm
  · rintro ⟨⟨a, ha, rfl⟩, hw, rfl⟩
    have hv : (a, w) ∈ V := by
      have h := V.add_mem ha (hbox w hw)
      simpa using h
    refine ⟨⟨(x, (a, w)), hx, hv⟩, ?_⟩
    refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
    show fr ⟨(a, w), hv⟩ = fr (split (eA.symm ⟨ι a, _⟩, fun d => w d.1))
    rw [show eA.symm ⟨ι a, ⟨a, ha, rfl⟩⟩ = ⟨a, ha⟩ from eA.symm_apply_eq.2 (Subtype.ext rfl)]
    exact congrArg fr (split.apply_symm_apply ⟨(a, w), hv⟩).symm

/-- A link with the box components of its vectors moved by a linear automorphism that keeps those
before `i` is a link: the same manifold with its framing composed with the automorphism. -/
theorem Link.exists_boxTurned {i : Fin n} (Y : Link n i) (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hT : ∀ w, ∀ d : Fin n, d.val < i.val → T w d = w d) :
    ∃ Y' : Link n i, Y'.cell.1.2 (0 : Fin 1) =
      (fun z : GraphInf (EuclideanSpace ℝ (Fin n))
          (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 =>
        ((((z.1.1, (z.1.2.1, T z.1.2.2)), z.2)) :
          GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0)) ⁻¹'
        Y.cell.1.2 (0 : Fin 1) := by
  obtain ⟨r, hr⟩ := Y.cell.2.1
  obtain ⟨σ, hI, hG⟩ := hr (0 : Fin 1)
  have hT' : ∀ w, ∀ d : Fin n, d.val < i.val → T.symm w d = w d := fun w d hd => by
    conv_rhs => rw [← T.apply_symm_apply w, hT _ d hd]
  have hV : ∀ (x : σ.M), ∀ u ∈ verticalSpace σ.M (x : Total r n 0), ∀ w : Fin n → ℝ,
      (∀ d : Fin n, d.val < i.val → w d = u.2 d) →
        ((u.1, w) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace σ.M (x : Total r n 0) := by
    intro x u hu w hw
    have h := Submodule.add_mem _ hu (Y.mem_verticalSpace_box σ hI hG x.2 (w - u.2) fun d hd =>
      show w d - u.2 d = 0 by rw [hw d hd, sub_self])
    simpa [Prod.add_def] using h
  let Φ : ∀ x : σ.M, verticalSpace σ.M (x : Total r n 0) ≃ₗ[ℝ]
      verticalSpace σ.M (x : Total r n 0) := fun x =>
    { toFun := fun u => ⟨(u.1.1, T u.1.2), hV x _ u.2 _ (hT _)⟩
      map_add' := fun u v => Subtype.ext (Prod.ext rfl (map_add T u.1.2 v.1.2))
      map_smul' := fun c u => Subtype.ext (Prod.ext rfl (map_smul T c u.1.2))
      invFun := fun u => ⟨(u.1.1, T.symm u.1.2), hV x _ u.2 _ (hT' _)⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl (T.symm_apply_apply u.1.2))
      right_inv := fun u => Subtype.ext (Prod.ext rfl (T.apply_symm_apply u.1.2)) }
  let φ : verticalBundle σ.M → verticalBundle σ.M := fun q =>
    ⟨(q.1.1, (q.1.2.1, T q.1.2.2)), q.2.1, hV ⟨q.1.1, q.2.1⟩ _ q.2.2 _ (hT _)⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    unfold HigherBord.Total
    fun_prop
  let τ : Link.Simplex n i.val r := StrSimplex.ofContinuous σ.toPBordSimplex σ.base
    σ.continuous_base (fun x => (Φ x).trans (σ.triv x)) (σ.continuous_triv.comp hφ)
  have hτ : τ.graphInf = (fun z : GraphInf (EuclideanSpace ℝ (Fin n))
      (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 =>
        (((z.1.1, (z.1.2.1, T z.1.2.2)), z.2) : GraphInf (EuclideanSpace ℝ (Fin n))
          (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0)) ⁻¹' Y.cell.1.2 (0 : Fin 1) := by
    rw [← hG]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩
    · rintro ⟨q, hq⟩
      obtain ⟨⟨z1, z2, z3⟩, z4⟩ := z
      have e1 : q.1.1.toInf = z1 := congrArg (fun y => y.1.1) hq
      have e2 : extendZero r q.1.2.1 = z2 := congrArg (fun y => y.1.2.1) hq
      have e3 : q.1.2.2 = T z3 := congrArg (fun y => y.1.2.2) hq
      have e4 : σ.total q = z4 := congrArg Prod.snd hq
      subst e1 e2 e4
      let q' : verticalBundle σ.M := ⟨(q.1.1, (q.1.2.1, z3)), q.2.1,
        hV ⟨q.1.1, q.2.1⟩ _ q.2.2 _ fun d hd => by rw [e3, hT _ d hd]⟩
      have hq' : φ q' = q := Subtype.ext (Prod.ext rfl (Prod.ext rfl e3.symm))
      exact ⟨q', Prod.ext rfl (congrArg σ.total hq' :)⟩
  refine ⟨⟨⟨(Y.cell.1.1, fun _ => τ.graphInf), ⟨r, fun _ => ⟨τ, hI, rfl⟩⟩,
    Subsingleton.pairwise⟩, Y.intervals_eq, fun z hz d hd => ?_, fun z hz t ht hbox => ?_⟩, hτ⟩
  · have hm : z ∈ τ.graphInf := hz
    rw [hτ] at hm
    have hz' := Y.closed _ hm d hd
    exact ⟨hz'.1, (hT _ d hd).symm.trans hz'.2⟩
  · show _ ∈ τ.graphInf
    have hz' : z ∈ τ.graphInf := hz
    rw [hτ] at hz' ⊢
    exact Y.cylinder _ hz' t ht hbox

end CobordismSingularities
