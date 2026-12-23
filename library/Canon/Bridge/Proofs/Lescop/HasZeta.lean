import Canon.Bridge.Proofs.Lescop.LinkZeta
import Canon.Lemmas.Lescop.FamilyComap
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleBraidClosure
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryLink

/-!
# `ζ` of a link in space exists, is unique and is an invariant of isotopy

The exponential sum of the Alexander–Conway function is fixed by the function, and the function
by the clause on closed braids.  So a link with a component has exactly one `ζ`, and isotopic
links, whatever the names of their components, have the same one.

## Main results

* `Canon.Link.existsUnique_hasZeta`
* `Canon.Link.HasZeta.of_isIsotopic`
-/

noncomputable section

open Complex Filter Topology

namespace Lescop

/-- `ζ` does not depend on the names of the variables. -/
theorem linkZeta_univ_mapDomain_comp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (p : AddMonoidAlgebra ℤ (κ → ℚ)) :
    linkZeta Finset.univ (AddMonoidAlgebra.mapDomain (fun v => v ∘ e) p) =
      linkZeta Finset.univ p := by
  have h := linkZeta_mapDomain_comp e.toEmbedding Finset.univ p
  rwa [Finset.map_univ_equiv] at h

end Lescop

namespace Canon

/-- The values determine the sum. -/
theorem alexanderConwayValue_injective (m : ℕ) :
    Function.Injective (alexanderConwayValue (m := m)) := by
  intro p q h
  let d : (Fin m → ℂ) → ℂ := fun u => if m = 1 then ∏ j, (exp (u j) - exp (-u j)) else 1
  have hd : Continuous d := by
    by_cases hm : m = 1 <;> simp only [d, hm, ↓reduceIte] <;> fun_prop
  have h1 : exp (1 : ℂ) ≠ exp (-1) := by
    rw [← ofReal_one, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, Ne, ofReal_inj,
      Real.exp_eq_exp]
    norm_num
  have h0 : d (fun _ => 1) ≠ 0 := by
    by_cases hm : m = 1 <;> simp [d, hm, sub_ne_zero.2 h1]
  refine sub_eq_zero.1 (squaresHom_eq_zero_of_eventually (u₀ := fun _ => 1) ?_)
  filter_upwards [hd.continuousAt.eventually_ne h0] with u hu
  have hpq := congrFun h u
  rw [alexanderConwayValue_eq_squaresHom, alexanderConwayValue_eq_squaresHom,
    div_left_inj' hu] at hpq
  rw [map_sub, hpq, sub_self]

/-- The value after the variables are renamed. -/
theorem alexanderConwayValue_mapDomain_comp {m k : ℕ} (e : Fin m ≃ Fin k)
    (p : AddMonoidAlgebra ℤ (Fin k → ℚ)) (u : Fin m → ℂ) :
    alexanderConwayValue (AddMonoidAlgebra.mapDomain (fun v => v ∘ e) p) u =
      alexanderConwayValue p (u ∘ e.symm) := by
  obtain rfl : m = k := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [alexanderConwayValue, alexanderConwayValue, AddMonoidAlgebra.mapDomain,
    AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
  congr 1
  · exact Finsupp.sum_congr fun v _ => congrArg _ (congrArg exp (congrArg (2 * ·)
      (Fintype.sum_equiv e _ _ fun j => by simp)))
  · split_ifs
    · exact Fintype.prod_equiv e _ _ fun j => by simp
    · rfl

namespace Link

variable {M M' : Link}

/-- An ambient isotopy carries the Alexander–Conway function of a link to that of its image, the
names of the components carried along. -/
theorem IsAlexanderConwayFunction.apply_eq_of_isotopy
    (e : Fin M.numComponents ≃ Fin M'.numComponents) (ψ : AmbientIsotopy)
    (r : Fin M.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (M.curve i t) = M'.curve (e i) ((r i).toFun t))
    {f : (Fin M.numComponents → ℂ) → ℂ} (hf : M.IsAlexanderConwayFunction f)
    {f' : (Fin M'.numComponents → ℂ) → ℂ} (hf' : M'.IsAlexanderConwayFunction f')
    {u : Fin M.numComponents → ℂ} (hu : ∀ j, exp (u j) ≠ exp (-u j)) :
    f u = f' (u ∘ e.symm) := by
  obtain ⟨φ, hφ, -⟩ := SpatialFramedLink.exists_framingNumber_eq_apply M fun _ => 0
  obtain ⟨φ', hφ', hnum⟩ := SpatialFramedLink.exists_framingNumber_eq_apply M' fun i =>
    (⟨M, φ, hφ⟩ : SpatialFramedLink).framingNumber (e.symm i)
  have hvia := SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨M, φ, hφ⟩)
    (G := ⟨M', φ', hφ'⟩) e ψ r H fun i => (hnum (e i)).trans (by rw [e.symm_apply_apply])
  obtain ⟨m, β, l, hl⟩ := BraidGroup.exists_isLabelledClosure_succ ⟨M, φ, hφ⟩
    (Nat.pos_of_ne_zero hf.1.1)
  obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective β
  have h := hf.2 φ hφ m w l hl u (hu _)
  obtain ⟨w', hw', L, hg, strand, e', hp, hlab, hiso⟩ := hl
  have hlab' : w'.LabelsPositions L strand ((e'.trans e).symm ∘ e ∘ l) := by
    convert hlab using 1
    funext p
    simp
  have h' := hf'.2 φ' hφ' m w (e ∘ l)
    ⟨w', hw', L, hg, strand, e'.trans e, hp, hlab', hiso.trans hvia⟩ (u ∘ e.symm)
    (by simpa using hu _)
  rw [show (u ∘ e.symm) ∘ e ∘ l = u ∘ l by ext; simp] at h'
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h'
  exact mul_right_cancel₀ (sub_ne_zero.2 (hu _)) (h.trans h'.symm)

/-- An ambient isotopy carries the exponential sum of the Alexander–Conway function along. -/
theorem IsAlexanderConwayFunction.eq_mapDomain_of_isotopy
    (e : Fin M.numComponents ≃ Fin M'.numComponents) (ψ : AmbientIsotopy)
    (r : Fin M.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (M.curve i t) = M'.curve (e i) ((r i).toFun t))
    {p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)}
    (hp : M.IsAlexanderConwayFunction (alexanderConwayValue p))
    {p' : AddMonoidAlgebra ℤ (Fin M'.numComponents → ℚ)}
    (hp' : M'.IsAlexanderConwayFunction (alexanderConwayValue p')) :
    p = AddMonoidAlgebra.mapDomain (fun v => v ∘ e) p' :=
  alexanderConwayValue_injective _ <| alexanderConwayValue_eq_of_forall fun u hu => by
    rw [alexanderConwayValue_mapDomain_comp, hp.apply_eq_of_isotopy e ψ r H hp' hu]

/-- A link with a component has a `ζ`. -/
theorem exists_hasZeta (hM : M.numComponents ≠ 0) : ∃ z, M.HasZeta z := by
  obtain ⟨f, hf⟩ := M.exists_isAlexanderConwayFunction hM
  obtain ⟨p, -, -, rfl⟩ := hf.1.2
  exact ⟨_, p, hf, rfl⟩

/-- A link with a component has exactly one `ζ`. -/
theorem existsUnique_hasZeta (M : Link) (hM : M.numComponents ≠ 0) : ∃! z, M.HasZeta z := by
  obtain ⟨_, p, hp, rfl⟩ := exists_hasZeta hM
  refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [hq.eq_mapDomain_of_isotopy (Equiv.refl _) .refl (fun _ => .id) (fun _ _ => rfl) hp]
  exact Lescop.linkZeta_univ_mapDomain_comp (Equiv.refl _) p

/-- Isotopic links have the same `ζ`. -/
theorem HasZeta.of_isIsotopic {z : ℚ} (hz : M.HasZeta z) (h : M.IsIsotopic M') :
    M'.HasZeta z := by
  obtain ⟨e, ψ, r, H⟩ := h
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨f, hf⟩ := M'.exists_isAlexanderConwayFunction
    fun h0 => hp.1.1 ((Fin.equiv_iff_eq.1 ⟨e⟩).trans h0)
  obtain ⟨p', -, -, rfl⟩ := hf.1.2
  refine ⟨p', hf, ?_⟩
  rw [hp.eq_mapDomain_of_isotopy e ψ r H hf]
  exact Lescop.linkZeta_univ_mapDomain_comp e p'

end Link

end Canon

end
