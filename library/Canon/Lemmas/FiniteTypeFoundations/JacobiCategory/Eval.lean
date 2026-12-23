import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Linear forms on coloured diagrams from state sums

A tensor that is alternating and satisfies the Jacobi identity, with a vector for each colour,
gives an algebra map from coloured diagrams to the scalars: sum the state sums over the labels of
the legs, each leg contributing a coordinate of the vector of its colour. For the cross product
on three coordinates a strut becomes an inner product, a tripod a determinant and the theta
graph the number `-6`; these values separate the small diagrams.

## Main definitions

* `FiniteTypeFoundations.DiagramSpace.crossEval v`: the linear form of the cross product.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

namespace DiagramSpace

variable (k : Type u) [CommRing k] {C : Type}

/-- The linear form of the cross product and the vectors `v`: a graph goes to the sum, over the
labels of its legs, of the state sum times the coordinates of the vectors at the legs. -/
def crossEval (v : C → Fin 3 → k) : DiagramSpace k C →ₗ[k] k :=
  lift (fun L _ _ col => ∑ c : L → Fin 3, (∏ l, v (col l) (c l)) • Space.epsilonWeight k c)
    (fun L L' _ _ _ _ e col x => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin 3))) _ _ fun c => ?_
      have hc : (Equiv.arrowCongr e.symm (Equiv.refl (Fin 3))) c = c ∘ e := rfl
      have h : (Space.epsilonWeight k c).comp (Space.relabelLegs k e) =
          Space.epsilonWeight k (c ∘ e) := Space.hom_ext fun n G => by
        rw [LinearMap.comp_apply, Space.relabelLegs_of, ← Diagram.cls_fin, ← Diagram.cls_fin,
          Space.epsilonWeight, Space.weight_cls, Space.epsilonWeight, Space.weight_cls]
        exact Diagram.stateSum_relabelLegs _ G e c
      rw [hc, ← h, LinearMap.comp_apply]
      congr 1
      exact (Fintype.prod_equiv e _ _ fun l => rfl).symm)

variable {k}

/-- The value of the linear form on a graph. -/
theorem crossEval_of (v : C → Fin 3 → k) {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (G : Diagram V L) (col : L → C) :
    crossEval k v (of k G col) =
      ∑ c : L → Fin 3, (∏ l, v (col l) (c l)) * (G.stateSum epsilonInt c : ℤ) := by
  rw [crossEval, lift_of, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, Space.epsilonWeight_cls]

/-- The empty diagram goes to `1`. -/
theorem crossEval_one (v : C → Fin 3 → k) : crossEval k v 1 = 1 := by
  rw [one_def, crossEval_of, Fintype.sum_unique]
  have h : ∀ c : Fin 0 → Fin 3, (Diagram.nil (Fin 0) (Fin 0)).stateSum epsilonInt c = 1 :=
    fun c => by simp [Diagram.stateSum, Diagram.vertexProd, Diagram.IsColoring]
  rw [h]
  simp

/-- A disjoint union goes to the product of the values. -/
theorem crossEval_mul (v : C → Fin 3 → k) (x y : DiagramSpace k C) :
    crossEval k v (x * y) = crossEval k v x * crossEval k v y := by
  have h : (mulHom k C).compr₂ (crossEval k v) =
      (LinearMap.mul k k).compl₁₂ (crossEval k v) (crossEval k v) := by
    refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', mulHom_of_of,
      crossEval_of, crossEval_of, crossEval_of, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow L M (Fin 3)) _ _ fun c => ?_
    rw [← Sum.elim_comp_inl_inr c, Diagram.stateSum_sum, Int.cast_mul, Fintype.prod_sum_type]
    simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
      Sum.elim_inl, Sum.elim_inr, Function.comp_def]
    exact mul_mul_mul_comm _ _ _ _
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Changed colours take the vectors of the new colours. -/
theorem crossEval_recolour {C' : Type} (v : C' → Fin 3 → k) (u : C → C') (x : DiagramSpace k C) :
    crossEval k v (recolour k u x) = crossEval k (v ∘ u) x := by
  have h : (crossEval k v).comp (recolour k u).toLinearMap = crossEval k (v ∘ u) :=
    hom_ext fun n L _ _ G col => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, crossEval_of,
        Function.comp_apply]
  exact LinearMap.congr_fun h x

/-- A graph without vertices and with two legs is a strut. -/
theorem of_eq_strut {V L : Type} [Fintype V] [IsEmpty V] [Fintype L] (G : Diagram V L)
    (col : L → C) (a b : L) (hab : a ≠ b) (hL : ∀ l, l = a ∨ l = b) :
    of k G col = strut k (col a) (col b) := by
  classical
  let g : L ≃ Fin 2 :=
    { toFun := fun l => if l = a then 0 else 1
      invFun := ![a, b]
      left_inv := fun l => by rcases hL l with rfl | rfl <;> simp [hab.symm]
      right_inv := fun i => by fin_cases i <;> simp [hab.symm] }
  have : IsEmpty SmallDiagram.strut.V := inferInstanceAs (IsEmpty Empty)
  rw [strut, ← of_map G (Equiv.equivOfIsEmpty V SmallDiagram.strut.V) g col ![col a, col b]
    (fun l => by rcases hL l with rfl | rfl <;> simp [g, hab.symm])]
  refine congrArg (fun D => of k D _) (Diagram.ext fun z => ?_)
  rcases z with ⟨v, i⟩ | (j : Fin 2)
  · exact isEmptyElim v
  rcases h : (G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.equivOfIsEmpty V SmallDiagram.strut.V)
      (Equiv.refl (Fin 3))) g)).pair (Sum.inr j) with ⟨v, i⟩ | (j' : Fin 2)
  · exact isEmptyElim v
  have hne : j' ≠ j := fun e => Diagram.pair_ne _ _ (h.trans (by rw [e]))
  show _ = Sum.inr ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) j)
  congr 1
  fin_cases j <;> fin_cases j' <;> simp_all

/-- The two ends of a strut may be exchanged. -/
theorem strut_swap (x y : C) : strut k x y = strut k y x := by
  have : IsEmpty SmallDiagram.strut.V := inferInstanceAs (IsEmpty Empty)
  exact of_eq_strut (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![x, y] 1 0 (by decide)
    (fun l => by fin_cases l <;> simp)

/-- The state sum of the strut requires the two legs to have one label. -/
theorem stateSum_strutGraph (c : Fin 2 → Fin 3) :
    Diagram.stateSum (V := Empty) (L := Fin 2) epsilonInt SmallDiagram.strut.graph c =
      if c 0 = c 1 then 1 else 0 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt (V := Empty) (L := Fin 2) SmallDiagram.strut.graph c
    (Sum.elim (fun p => p.1.elim) fun _ => ()) (fun _ => ⟨Sum.inr 0, rfl⟩)
    (fun a b => by
      rcases a with ⟨e, _⟩ | a
      · exact e.elim
      rcases b with ⟨e, _⟩ | b
      · exact e.elim
      fin_cases a <;> fin_cases b <;> simp [SmallDiagram.strut])]
  simp only [Sum.elim_inr, Fin.forall_fin_two]
  rw [Fintype.sum_eq_single (fun _ : Unit => c 0) fun f hf =>
    if_neg fun h => hf (funext fun _ => h.1)]
  simp [Diagram.vertexProd]

/-- A strut goes to the inner product of the vectors of its two colours. -/
theorem crossEval_strut (v : C → Fin 3 → k) (x y : C) :
    crossEval k v (strut k x y) = ∑ a, v x a * v y a := by
  refine (crossEval_of v (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![x, y]).trans ?_
  simp only [stateSum_strutGraph]
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.prod_univ_two]

/-- The tripod goes to the determinant of the vectors of its three colours. -/
theorem crossEval_tripod (v : C → Fin 3 → k) (col : Fin 3 → C) :
    crossEval k v (of k Diagram.tripod col) =
      ∑ c : Fin 3 → Fin 3, (∏ l, v (col l) (c l)) * epsilon k (c 0) (c 1) (c 2) := by
  rw [crossEval_of]
  simp only [stateSum_epsilonInt_tripod, epsilon]

/-- The theta graph goes to `-6`. -/
theorem crossEval_theta (v : C → Fin 3 → k) (col : Empty → C) :
    crossEval k v (of k Diagram.theta col) = -6 := by
  rw [crossEval_of, Fintype.sum_unique, stateSum_epsilonInt_theta]
  simp

end DiagramSpace

end FiniteTypeFoundations

end
