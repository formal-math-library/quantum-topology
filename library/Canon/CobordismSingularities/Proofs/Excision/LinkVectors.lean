import Canon.CobordismSingularities.Collar.Proofs.LinkDirection
import Canon.Lemmas.CobordismSingularities.Coordinates
import Canon.CobordismSingularities.Proofs.Excision.CollarParts

/-!
# The vectors of a product with a link

At a point of a link that is the cylinder on a closed double with a framed orthant, each vector of
`ℝ^(n-j)` is the value of exactly one vector of the link.  So at a point of a product a frame of
the collar factor determines the vectors of the product, one for each basis vector, and these
determine the frame: its vectors are fixed linear combinations of the vectors of the product.

## Main definitions

* `CobordismSingularities.Excision.collarComb f u`: the combination of a collar frame.

## Main results

* `CobordismSingularities.Excision.isLinkVector_iff`: the vectors in terms of frame vectors.
* `CobordismSingularities.Excision.existsUnique_isLinkVector`: they exist and are unique.
* `CobordismSingularities.Excision.exists_collarFrame_coeff`: they determine the frame.
* `CobordismSingularities.Excision.isLinkVector_congr`: they see only the position in the link.
-/

open Set Bundle Canon.Bordism
open CobordismSingularities.Collar (LinkPiece slots slots_injective slots_apply_self
  slots_apply_castSucc orthantBundle withLast withLast_self linkDirection_eq_slots)

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- The combination with coefficients `u` of the vectors of a collar frame, the last of which is
the radial one. -/
def collarComb (hk : k < n) (f : Fin n → Ambient n)
    (u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) : Ambient n :=
  ∑ q, u q • f (Fin.castLE (by omega) q)

/-- The vectors of a product in terms of frame vectors. -/
theorem isLinkVector_iff (hk : k < n) (x : X.Label (Fin.last k).succ) (j : Fin (k + 1))
    (xE : HigherBord.TotalInf n 0) (f : Fin n → Ambient n) (d : Fin (n - (j : ℕ))) (e : Ambient n) :
    IsLinkVector x j xE f d e ↔ ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE ∧
      zE.2.snd = EuclideanSpace.single d (1 : ℝ) ∧
      ∃ u, zE.1.2.2 = slots k u ∧
        e = (linkEmb (k + 1) k zE.1.2.1, (0 : Fin n → ℝ)) + collarComb hk f u := by
  have hcomb : ∀ b (w : EuclideanSpace ℝ (Fin (n - (k + 1)))),
      ((if h : n - (k + 1) < n then b • f ⟨n - (k + 1), h⟩ else 0) +
        ∑ q, w q • f (q.castLE (Nat.sub_le _ _))) = collarComb hk f (withLast w b) := fun b w ↦ by
    rw [dif_pos (by omega : n - (k + 1) < n), collarComb, Fin.sum_univ_castSucc, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun q _ ↦ by simp [withLast]
    · simp [withLast]
      rfl
  unfold IsLinkVector
  refine exists_congr fun zE ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨b, w, h₁, h₂⟩
    exact ⟨withLast w b, h₁.trans (linkDirection_eq_slots _ _ b w), h₂.trans (by rw [hcomb])⟩
  · rintro ⟨u, h₁, h₂⟩
    refine ⟨u (Fin.last _), WithLp.toLp 2 fun q ↦ u q.castSucc, ?_, ?_⟩
    · rw [linkDirection_eq_slots, withLast_self]
      exact h₁
    · rw [hcomb, withLast_self]
      exact h₂

/-- The coordinates of the link are not those of a collar factor. -/
theorem linkEmb_apply_of_mem_collarCoords (v : ℕ → ℝ) {p : ℕ} (hp : p ∈ collarCoords k) :
    linkEmb (k + 1) k v p = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨q, hq⟩
  rcases hp with rfl | hp
  · exact absurd hq (by unfold linkCoord; split <;> omega)
  · have hlt : ∀ r, linkCoord (k + 1) k r < k + 1 ∨
        ∃ q', linkCoord (k + 1) k r = k + 1 + linkBody k q' := fun r ↦ by
      unfold linkCoord
      split
      · exact Or.inl (by omega)
      · exact Or.inr ⟨_, rfl⟩
    rcases hp with hp | ⟨hge, hdvd⟩
    · omega
    · rcases hlt q with h | ⟨q', h⟩
      · omega
      · rw [← hq, h, Nat.add_sub_cancel_left] at hdvd
        exact not_dvd_linkBody k q' hdvd

section Link

variable {r h e : ℕ} {j : Fin (k + 1)} {x : X.Label (Fin.last k).succ}
  (P : LinkPiece (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
    (Bundle.Trivial
      (WithDiscreteTopology (X.Label (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))))
      (EuclideanSpace ℝ (Fin (n - (j : ℕ))))) r h e (n - (k + 1)))
  {S : Set (HigherBord.TotalInf n 0)}
  (hP : X.link (Fin.last k) x j = P.graph k ∩ {z | z.1.1 ∈ S})

include hP in
/-- **The fibre of a link.** At a point of a link each value is that of exactly one vector, and
this correspondence is linear. -/
theorem exists_link_fibre {xE : HigherBord.TotalInf n 0}
    (hxE : ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (ι : V →ₗ[ℝ] ℕ → ℝ)
      (g : (V × EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n - (j : ℕ)))),
      ∀ vx vt val, (∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE ∧ zE.1.2 = (vx, vt) ∧
          zE.2.snd = val) ↔ ∃ v u, vx = ι v ∧ vt = slots k u ∧ val = g (v, u) := by
  obtain ⟨z₀, hz₀, rfl⟩ := hxE
  rw [hP] at hz₀
  obtain ⟨⟨q₀, u₀, h₁, -⟩, hS⟩ := hz₀
  obtain ⟨a, f, hf⟩ := P.exists_equiv q₀.1.1 q₀.2.1.1 q₀.2.2
  let ι : HigherBord.verticalSpace P.toPBord.M q₀.1.1 →ₗ[ℝ] ℕ → ℝ :=
    { toFun := fun v ↦ HigherBord.extendZero r v.1.1
      map_add' := fun v w ↦ funext fun p ↦ by
        simp only [HigherBord.extendZero, Submodule.coe_add, Prod.fst_add, Pi.add_apply]
        split <;> simp
      map_smul' := fun a v ↦ funext fun p ↦ by
        simp only [HigherBord.extendZero, Submodule.coe_smul, Prod.smul_fst, Pi.smul_apply,
          RingHom.id_apply]
        split <;> simp }
  refine ⟨_, inferInstance, inferInstance, ι, f, fun vx vt val ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨zE, hE, hx, hv, hval⟩
    rw [hP] at hE
    obtain ⟨⟨q, u, h₁', h₂, h₃, h₄⟩, -⟩ := hE
    have hq : q.1.1 = q₀.1.1 := by
      refine Prod.ext (HigherBord.extendZero_injective r ?_) (Prod.ext (funext fun i ↦ i.elim0) ?_)
      · exact h₁'.symm.trans ((congrArg (fun y : HigherBord.TotalInf n 0 ↦ y.1) hx).trans h₁)
      · refine Subtype.ext (funext fun i ↦ ?_)
        have e₁ : ∑ j, q.1.1.2.2.1 j = 1 := q.1.1.2.2.2
        have e₂ : ∑ j, q₀.1.1.2.2.1 j = 1 := q₀.1.1.2.2.2
        rw [Fin.sum_univ_one] at e₁ e₂
        rw [Fin.fin_one_eq_zero i, e₁, e₂]
    refine ⟨⟨q.1.2, hq ▸ q.2.1.2⟩, u, ?_, ?_, ?_⟩
    · exact (congrArg Prod.fst hv).symm.trans h₂
    · exact (congrArg Prod.snd hv).symm.trans h₃
    · rw [← hval, h₄, hf q hq u]
  · rintro ⟨v, u, rfl, rfl, rfl⟩
    let q : orthantBundle P.toPBord.M h :=
      ⟨(q₀.1.1, v.1), ⟨q₀.2.1.1, v.2⟩, q₀.2.2⟩
    refine ⟨((z₀.1.1, (ι v, slots k u)), P.total q u), ?_, rfl, rfl, ?_⟩
    · rw [hP]
      exact ⟨⟨q, u, h₁, rfl, rfl, rfl⟩, hS⟩
    · show (P.total q u).snd = f (v, u)
      rw [hf q rfl u]

include hP in
/-- The vector of a product for a basis vector exists and is unique. -/
theorem existsUnique_isLinkVector (hk : k < n) {xE : HigherBord.TotalInf n 0}
    (hxE : ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE) (f : Fin n → Ambient n)
    (d : Fin (n - (j : ℕ))) : ∃! e, IsLinkVector x j xE f d e := by
  obtain ⟨V, _, _, ι, g, hg⟩ := exists_link_fibre P hP hxE
  let w := g.symm (EuclideanSpace.single d (1 : ℝ))
  refine ⟨(linkEmb (k + 1) k (ι w.1), 0) + collarComb hk f w.2, ?_, fun e he ↦ ?_⟩
  · obtain ⟨zE, hE, hx, hv, hval⟩ := (hg _ _ _).2 ⟨w.1, w.2, rfl, rfl, (g.apply_symm_apply _).symm⟩
    refine (isLinkVector_iff hk x j xE f d _).2 ⟨zE, hE, hx, hval, w.2, ?_, ?_⟩ <;> rw [hv]
  · obtain ⟨zE, hE, hx, hval, u, hu, rfl⟩ := (isLinkVector_iff hk x j xE f d e).1 he
    obtain ⟨v, u', h₁, h₂, h₃⟩ := (hg _ _ _).1 ⟨zE, hE, hx, rfl, hval⟩
    have hw : w = (v, u') := by
      rw [← g.symm_apply_apply (v, u'), ← h₃]
    have hu' : u = u' := slots_injective (by omega) (hu.symm.trans h₂)
    rw [hw, h₁, hu']

include hP in
/-- **The frame from the vectors of a product.** The combinations of the vectors of the frame are
combinations of the vectors of the product, with coefficients which do not depend on the frame
and vanish only for the coefficient vector zero. -/
theorem exists_collarFrame_coeff (hk : k < n) {xE : HigherBord.TotalInf n 0}
    (hxE : ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE) :
    ∃ C : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - (j : ℕ))),
      Function.Injective C ∧ ∀ (f : Fin n → Ambient n) (v : Fin (n - (j : ℕ)) → Ambient n),
        (∀ d, IsLinkVector x j xE f d (v d)) → ∀ u, collarComb hk f u = ∑ d, C u d • v d := by
  obtain ⟨V, _, _, ι, g, hg⟩ := exists_link_fibre P hP hxE
  let comb : ∀ f, EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] Ambient n := fun f ↦
    { toFun := collarComb hk f
      map_add' := fun a b ↦ by simp [collarComb, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b ↦ by simp [collarComb, Finset.smul_sum, smul_smul] }
  let emb : V →ₗ[ℝ] Ambient n :=
    { toFun := fun a ↦ (linkEmb (k + 1) k (ι a), 0)
      map_add' := fun a b ↦ Prod.ext (by simp [linkEmb_add k.le_succ]) (add_zero _).symm
      map_smul' := fun a b ↦ Prod.ext (by
        rw [map_smul]
        exact Collar.push_smul (linkCoord_injective k.le_succ) a (ι b)) (smul_zero _).symm }
  refine ⟨g.toLinearMap.comp (LinearMap.inr ℝ V _), g.injective.comp LinearMap.inr_injective,
    fun f v hv u ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin (n - (j : ℕ))) →ₗ[ℝ] Ambient n :=
    ((emb.comp (LinearMap.fst ℝ V _)) + (comb f).comp (LinearMap.snd ℝ V _)).comp
      g.symm.toLinearMap
  have hφ : ∀ d, φ (EuclideanSpace.single d (1 : ℝ)) = v d := fun d ↦ by
    obtain ⟨zE, hE, hx, hval, u', hu, he⟩ := (isLinkVector_iff hk x j xE f d _).1 (hv d)
    obtain ⟨a, u'', h₁, h₂, h₃⟩ := (hg _ _ _).1 ⟨zE, hE, hx, rfl, hval⟩
    have hu' : u' = u'' := slots_injective (by omega) (hu.symm.trans h₂)
    rw [he, h₁, hu']
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply]
    rw [h₃, g.symm_apply_apply]
    rfl
  set a := g (0, u)
  have hu : φ a = collarComb hk f u := by
    simp only [φ, a, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
      g.symm_apply_apply]
    rw [LinearMap.fst_apply, LinearMap.snd_apply, map_zero, zero_add]
    rfl
  have hsum : a = ∑ d, a d • EuclideanSpace.single d (1 : ℝ) := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    simp [Pi.single_apply]
  rw [← hu, hsum, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [map_smul, hφ]; rfl

include hP in
/-- The vectors of a product see only the position in the link, not its times. -/
theorem isLinkVector_congr {xE xE' : HigherBord.TotalInf n 0} (h : xE.1 = xE'.1)
    (hxE' : ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE') {f : Fin n → Ambient n}
    {d : Fin (n - (j : ℕ))} {e : Ambient n} (he : IsLinkVector x j xE f d e) :
    IsLinkVector x j xE' f d e := by
  obtain ⟨zE, hE, hx, hval, b, w, hw, hew⟩ := he
  obtain ⟨zE', hE', rfl⟩ := hxE'
  rw [hP] at hE hE'
  obtain ⟨⟨q, u, h₁, h₂, h₃, h₄⟩, -⟩ := hE
  refine ⟨((zE'.1.1, zE.1.2), zE.2), ?_, rfl, hval, b, w, hw, hew⟩
  rw [hP]
  exact ⟨⟨q, u, ((h.symm.trans (congrArg Prod.fst hx).symm : _)).trans h₁, h₂, h₃, h₄⟩, hE'.2⟩

end Link

end CobordismSingularities.Excision
