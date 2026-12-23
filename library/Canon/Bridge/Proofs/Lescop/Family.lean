import Canon.Bridge.Proofs.Lescop.LinkZeta
import Canon.Lemmas.Lescop.FamilyComap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorresRelation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryLink
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureDotted

/-!
# The potential family of a link in space

The numerators of the Alexander–Conway functions of the sublinks of a link, each in the variables
of its components, are a potential family: the relations of Torres hold between the functions, so
between the exponential sums.

## Main results

* `Canon.Link.exists_potentialFamily`
-/

noncomputable section

open AddMonoidAlgebra Complex Finset Function Lescop Filter Topology

namespace Canon

/-- A sum with changed exponents at the squares of the exponentials is a sum over the terms. -/
theorem squaresHom_mapDomain {n m : ℕ} (g : (Fin m → ℚ) → (Fin n → ℚ)) (w : Fin n → ℂ)
    (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) :
    squaresHom w (mapDomain g p) =
      p.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (g v j : ℂ) * w j) := by
  rw [squaresHom_apply, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun v a b => by push_cast; ring]

/-- Extending the exponents by zero restricts the variables. -/
theorem squaresHom_mapDomain_extend {n m : ℕ} (σ : Fin m ↪ Fin n) (w : Fin n → ℂ)
    (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) :
    squaresHom w (mapDomain (fun v => extend σ v 0) p) = squaresHom (w ∘ σ) p := by
  rw [squaresHom_mapDomain, squaresHom_apply]
  refine Finsupp.sum_congr fun v _ => ?_
  congr 3
  refine (Fintype.sum_of_injective σ σ.injective _ _ (fun j hj => ?_) fun i => ?_).symm
  · simp [extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ⟨i, hi⟩]
  · simp [σ.injective.extend_apply]

/-- Setting a variable to zero. -/
theorem squaresHom_setZero {n : ℕ} (i : Fin n) (w : Fin n → ℂ)
    (p : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    squaresHom w (setZero i p) = squaresHom (update w i 0) p := by
  rw [setZero, squaresHom_mapDomain, squaresHom_apply]
  refine Finsupp.sum_congr fun v _ => ?_
  congr 3
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

namespace Link

variable (M : Link)

/-- The numerator of the Alexander–Conway function of a sublink, in the variables of its
components. -/
def IsSublinkNumerator (C : Finset (Fin M.numComponents))
    (q : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)) : Prop :=
  ∃ p : AddMonoidAlgebra ℤ (Fin (M.sublink C).numComponents → ℚ),
    (M.sublink C).IsAlexanderConwayFunction (alexanderConwayValue p) ∧
    (M.sublink C).IsSymmetrisedAlexanderPolynomial p ∧
    ((M.sublink C).numComponents = 1 → (p.coeff.sum fun _ c => c) = 1) ∧
    q = mapDomain (fun v => extend (C.orderEmbOfFin rfl) v 0) p

/-- Every nonempty sublink has a numerator. -/
theorem exists_isSublinkNumerator {C : Finset (Fin M.numComponents)} (hC : C.Nonempty) :
    ∃ q, M.IsSublinkNumerator C q := by
  obtain ⟨f, hf⟩ := (M.sublink C).exists_isAlexanderConwayFunction hC.card_pos.ne'
  obtain ⟨-, p, hp, h1, rfl⟩ := hf.1
  exact ⟨_, p, hf, hp, h1, rfl⟩

variable {M}

/-- The numerator of a sublink has the variables of its components only. -/
theorem IsSublinkNumerator.supported {C : Finset (Fin M.numComponents)}
    {q : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)} (h : M.IsSublinkNumerator C q) :
    ∀ v ∈ q.coeff.support, ∀ i ∉ C, v i = 0 := by
  classical
  obtain ⟨p, -, -, -, rfl⟩ := h
  intro v hv i hi
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
  exact extend_apply' _ _ _ fun ⟨a, ha⟩ => hi (ha ▸ C.orderEmbOfFin_mem rfl a)

/-- The numerator of a knot has total one and is symmetric. -/
theorem IsSublinkNumerator.total_symmetric {i : Fin M.numComponents}
    {q : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)} (h : M.IsSublinkNumerator {i} q) :
    (q.coeff.sum fun _ c => c) = 1 ∧ mapDomain (fun v => -v) q = q := by
  classical
  obtain ⟨p, -, hp, h1, rfl⟩ := h
  have hn : (M.sublink {i}).numComponents = 1 := Finset.card_singleton i
  have hsum : ∀ {A B : Type} (g : A → B) (r : AddMonoidAlgebra ℤ A),
      ((mapDomain g r).coeff.sum fun _ c => c) = r.coeff.sum fun _ c => c := fun g r => by
    rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  obtain ⟨x, φ, -, -, hs⟩ := hp
  have hs' : mapDomain Neg.neg p = p := hs.resolve_right fun e => by
    have := (hsum Neg.neg p).symm
    rw [e, coeff_neg, Finsupp.sum_neg_index (by simp)] at this
    simp [h1 hn] at this
  refine ⟨(hsum _ _).trans (h1 hn), ?_⟩
  conv_rhs => rw [← hs']
  have hcomp : ∀ {A B D : Type} (f : B → D) (g : A → B) (r : AddMonoidAlgebra ℤ A),
      mapDomain f (mapDomain g r) = mapDomain (f ∘ g) r := fun f g r => by
    ext : 1
    simp [AddMonoidAlgebra.mapDomain, Finsupp.mapDomain_comp]
  refine (hcomp _ _ p).trans (Eq.trans ?_ (hcomp _ _ p).symm)
  have hneg : ∀ {m : ℕ} (σ : Fin m → Fin M.numComponents) (v : Fin m → ℚ),
      -extend σ v 0 = extend σ (-v) 0 := fun σ v => by rw [← extend_neg, neg_zero]
  exact congrArg (fun f => mapDomain f p) (funext fun v => hneg _ v)

/-- The relation of Torres between the numerators of two sublinks. -/
theorem IsSublinkNumerator.torres {e : Matrix (Fin M.numComponents) (Fin M.numComponents) ℤ}
    (he : ∀ i j (h : i ≠ j), e i j = M.linkingNumber h) {C : Finset (Fin M.numComponents)}
    {k : Fin M.numComponents} (hk : k ∉ C) (hC : C.Nonempty) {C' : Finset (Fin M.numComponents)}
    (hC' : C' = insert k C)
    {q q' : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)} (hq : M.IsSublinkNumerator C q)
    (hq' : M.IsSublinkNumerator C' q') :
    setZero k q' * denominator C = bracket (linkVector e k C) * q := by
  classical
  obtain ⟨p, hf, -, -, rfl⟩ := hq
  obtain ⟨p', hf', -, -, rfl⟩ := hq'
  set σ := C.orderEmbOfFin rfl
  set σ' := C'.orderEmbOfFin rfl
  let O := C'.orderIsoOfFin rfl
  let ι : Fin C.card → Fin C'.card := fun a =>
    O.symm ⟨σ a, hC' ▸ mem_insert_of_mem (C.orderEmbOfFin_mem rfl a)⟩
  let K : Fin C'.card := O.symm ⟨k, hC' ▸ mem_insert_self k C⟩
  have hO : ∀ x, σ' (O.symm x) = x := fun x => by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (O.apply_symm_apply x)
  have hι : ∀ a, σ' (ι a) = σ a := fun a => hO _
  have hK : σ' K = k := hO _
  have hinj : Injective ι := fun a b h => σ.injective (by rw [← hι, ← hι, h])
  have hrange : ∀ j, j ≠ K ↔ j ∈ Set.range ι := fun j => by
    refine ⟨fun hj => ?_, ?_⟩
    · have hm : σ' j ∈ insert k C := by rw [← hC']; exact C'.orderEmbOfFin_mem rfl j
      obtain hjk | hjC := mem_insert.1 hm
      · exact absurd (σ'.injective (hjk.trans hK.symm)) hj
      · have : σ' j ∈ Set.range σ := by rw [range_orderEmbOfFin]; exact mem_coe.2 hjC
        obtain ⟨a, ha⟩ := this
        exact ⟨a, σ'.injective ((hι a).trans ha)⟩
    · rintro ⟨a, rfl⟩ e
      have he' : σ a = k := by rw [← hι a, e, hK]
      exact hk (he' ▸ C.orderEmbOfFin_mem rfl a)
  have hcard : C'.card = C.card + 1 := hC' ▸ card_insert_of_notMem hk
  have hev : ∀ᶠ w : Fin M.numComponents → ℂ in 𝓝 fun _ => 1, ∀ j, exp (w j) ≠ exp (-w j) := by
    refine eventually_all.2 fun j => ?_
    refine (ContinuousAt.eventually_ne (g := fun w : Fin M.numComponents → ℂ =>
      exp (w j) - exp (-w j)) (by fun_prop) ?_).mono fun w hw => sub_ne_zero.1 hw
    intro h
    simp only [sub_eq_zero] at h
    rw [← ofReal_one, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp] at h
    linarith [Real.exp_injective (ofReal_injective h)]
  refine sub_eq_zero.1 (squaresHom_eq_zero_of_eventually (u₀ := fun _ => 1) ?_)
  filter_upwards [hev] with w hw
  set v : Fin C'.card → ℂ := update w k 0 ∘ σ'
  have hvι : v ∘ ι = w ∘ σ := funext fun a => by
    simp only [v, comp_apply, hι]
    have hne : σ a ≠ k := fun e' => hk (e' ▸ C.orderEmbOfFin_mem rfl a)
    exact update_of_ne hne _ _
  have h := Link.IsAlexanderConwayFunction.apply_of_component_one hf hf' (ι := ι) hinj K hrange
    (fun a => congrArg M.curve (hι a)) (fun a => e k (σ a)) (fun a ha => ?_)
    (v := v) (by simp [v, hK])
    (fun a => by rw [show v (ι a) = w (σ a) from congrFun hvι a]; exact hw _)
  swap
  · rw [he k (σ a) fun e => hk (e ▸ C.orderEmbOfFin_mem rfl a)]
    simp only [Link.linkingNumber]
    rw [linkingNumber_comm]
    · unfold Canon.linkingNumber
      show round (gaussLinkingIntegral (M.curve (σ' K)) (M.curve (σ' (ι a)))) = _
      rw [hK]
      exact congrArg (fun x => round (gaussLinkingIntegral (M.curve k) (M.curve x))) (hι a)
    · exact (M.sublink C').areDisjointLoops (Ne.symm ha)
  have hm : (M.sublink C').numComponents ≠ 1 := by
    show C'.card ≠ 1
    have := hC.card_pos
    omega
  have hden : squaresHom w (denominator C) =
      if C.card = 1 then ∏ a, (exp ((w ∘ σ) a) - exp (-(w ∘ σ) a)) else 1 := by
    rw [denominator]
    split_ifs with h1
    · obtain ⟨j, rfl⟩ := card_eq_one.1 h1
      have hj : ∀ a, σ a = j := fun a =>
        mem_singleton.1 (({j} : Finset _).orderEmbOfFin_mem rfl a)
      rw [squaresHom_bracket]
      have : Subsingleton (Fin ({j} : Finset (Fin M.numComponents)).card) :=
        Fin.subsingleton_iff_le_one.2 (card_singleton j).le
      rw [Fintype.prod_subsingleton _ ⟨0, by simp⟩]
      simp [indicatorVector, hj, apply_ite (Rat.cast : ℚ → ℂ)]
    · exact map_one _
  have hbr : squaresHom w (bracket (linkVector e k C)) =
      exp (∑ a, (e k (σ a) : ℂ) * v (ι a)) - exp (-∑ a, (e k (σ a) : ℂ) * v (ι a)) := by
    rw [squaresHom_bracket]
    have : ∑ j, (linkVector e k C j : ℂ) * w j = ∑ a, (e k (σ a) : ℂ) * v (ι a) := by
      refine (Fintype.sum_of_injective σ σ.injective _ _ (fun j hj => ?_) fun a => ?_).symm
      · rw [range_orderEmbOfFin, mem_coe] at hj
        simp [linkVector, hj]
      · rw [show v (ι a) = w (σ a) from congrFun hvι a]
        rw [linkVector, if_pos (show σ a ∈ C from C.orderEmbOfFin_mem rfl a), Rat.cast_intCast]
    rw [this]
  rw [map_sub, map_mul, map_mul, squaresHom_setZero, hden, hbr]
  refine Eq.trans (congrArg₂ (fun a b => a * _ - _ * b)
    (squaresHom_mapDomain_extend σ'.toEmbedding (update w k 0) p')
    (squaresHom_mapDomain_extend σ.toEmbedding w p)) ?_
  show squaresHom v p' * _ - _ * squaresHom (w ∘ σ) p = 0
  replace h := ((alexanderConwayValue_eq_squaresHom p' v).symm.trans h).trans
    (congrArg (_ * ·) (alexanderConwayValue_eq_squaresHom p _))
  rw [if_neg hm, div_one] at h
  replace h := h.trans (congrArg (fun u : Fin (M.sublink C).numComponents → ℂ =>
    (exp (∑ a, (e k (σ a) : ℂ) * v (ι a)) - exp (-∑ a, (e k (σ a) : ℂ) * v (ι a))) *
      (squaresHom u p / if (M.sublink C).numComponents = 1 then
        ∏ j, (exp (u j) - exp (-u j)) else 1)) hvι)
  rw [show squaresHom v p' = _ from h]
  have key : ∀ E P D : ℂ, D ≠ 0 → E * (P / D) * D - E * P = 0 := fun E P D hD => by
    rw [mul_assoc, div_mul_cancel₀ _ hD, sub_self]
  by_cases h1 : C.card = 1
  · rw [if_pos h1, if_pos (show (M.sublink C).numComponents = 1 from h1)]
    exact key _ _ _ (prod_ne_zero_iff.2 fun a _ => sub_ne_zero.2 (hw _))
  · rw [if_neg h1, if_neg (show (M.sublink C).numComponents ≠ 1 from h1)]
    exact key _ _ _ one_ne_zero

variable (M)

/-- The numerators of the sublinks of a link in space are a potential family, and its `ζ` are
those of the sublinks. -/
theorem exists_potentialFamily (e : Matrix (Fin M.numComponents) (Fin M.numComponents) ℤ)
    (he : ∀ i j (h : i ≠ j), e i j = M.linkingNumber h) :
    ∃ F : PotentialFamily e, ∀ C : Finset (Fin M.numComponents), C.Nonempty →
      M.IsSublinkNumerator C (F.poly C) ∧ (M.sublink C).HasZeta (F.zeta C) := by
  classical
  have hex : ∀ C : Finset (Fin M.numComponents), ∃ q,
      (C.Nonempty → M.IsSublinkNumerator C q) ∧ (∀ v ∈ q.coeff.support, ∀ i ∉ C, v i = 0) := by
    intro C
    by_cases hC : C.Nonempty
    · obtain ⟨q, hq⟩ := M.exists_isSublinkNumerator hC
      exact ⟨q, fun _ => hq, hq.supported⟩
    · exact ⟨0, fun h => absurd h hC, by simp⟩
  choose P hP hsupp using hex
  refine ⟨⟨P, hsupp, fun i => (hP _ (singleton_nonempty i)).total_symmetric.1,
    fun i => (hP _ (singleton_nonempty i)).total_symmetric.2,
    fun C i hi hC => (hP _ hC).torres he hi hC rfl (hP _ (insert_nonempty i C))⟩,
    fun C hC => ⟨hP C hC, ?_⟩⟩
  obtain ⟨p, hf, -, -, hq⟩ := hP C hC
  refine ⟨p, hf, ?_⟩
  show linkZeta C (P C) = _
  rw [hq]
  refine Eq.trans ?_ (linkZeta_mapDomain_extend (C.orderEmbOfFin rfl).toEmbedding univ p)
  congr 1
  exact (C.map_orderEmbOfFin_univ rfl).symm

end Link

end Canon
