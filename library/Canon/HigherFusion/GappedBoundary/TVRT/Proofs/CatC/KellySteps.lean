/-
Functors between families of Kelly products over the fibres of maps of finite pointed sets.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.FibreProducts
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellySmall

/-!
# Functors over maps of finite pointed sets

The functors between families of objects of Kelly products over fibres that are right exact in the
variables over each point compose, exist over every map, and have the transformations that are seen
at products of objects.

## Main results

* `FurtherProofs.CatC.FibreProducts.IsStep.existsUnique`: transformations are known at products of
  objects.
* `FurtherProofs.CatC.FibreProducts.exists_isStep`: there is a functor over every map.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC.FibreProducts

variable {m : SegalGamma} {A : Fin m → RexCat.{0, 0, 0} ℂ} {K : FibreProducts A}

/-- The fibres of a map over distinct points are disjoint. -/
theorem pairwise_disjoint_fibre {k l : SegalGamma} (g : k ⟶ l) : Pairwise fun j j' : Fin l =>
    Disjoint {i : Fin k | g.hom.toFun i.succ = j.succ} {i | g.hom.toFun i.succ = j'.succ} :=
  fun _ _ h => Set.disjoint_left.2 fun _ hi hi' => h (Fin.succ_injective _ (hi.symm.trans hi'))

/-- The fibre of a composite. -/
theorem iUnion_fibre {k l n : SegalGamma} (g : k ⟶ l) (g' : l ⟶ n) (j : Fin n) :
    ⋃ i ∈ {i : Fin l | g'.hom.toFun i.succ = j.succ}, {i' : Fin k | g.hom.toFun i'.succ = i.succ} =
      {i | (g ≫ g').hom.toFun i.succ = j.succ} := by
  ext i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, hl, hi⟩ := Set.mem_iUnion₂.1 h
    exact (congrArg g'.hom.toFun hi).trans hl
  · have h0 : g.hom.toFun i.succ ≠ 0 := fun h0 =>
      (Fin.succ_ne_zero j) (h.symm.trans ((congrArg g'.hom.toFun h0).trans g'.hom.map_point))
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 h0
    exact Set.mem_iUnion₂.2 ⟨l, (congrArg g'.hom.toFun hl).trans h, hl.symm⟩

/-- The identity is a functor over the identity. -/
theorem isStep_id {k : SegalGamma} (r : m ⟶ k) : K.IsStep (𝟙 k) (𝟭 (K.Fam r)) := by
  intro j
  have h : {i | (𝟙 k : k ⟶ k).hom.toFun i.succ = j.succ} = {j} := Set.ext fun _ => Fin.succ_inj
  rw [h]
  exact (isKelly_eval j).isMultiRex

/-- Functors over maps compose. -/
theorem IsStep.comp {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {T : K.Fam r ⥤ K.Fam (r ≫ g)} {T' : K.Fam (r ≫ g) ⥤ K.Fam (r ≫ g ≫ g')} (hT : K.IsStep g T)
    (hT' : K.IsStep (r := r ≫ g) g' T') : K.IsStep (g ≫ g') (T ⋙ T') := by
  intro j
  have h := IsMultiRex.pi_comp (pairwise_disjoint_fibre g) hT (hT' j)
  rw [iUnion_fibre] at h
  exact h

/-- Transformations are known at the products of objects. -/
theorem IsStep.existsUnique {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {T T' : K.Fam r ⥤ K.Fam (r ≫ g)} (hT : K.IsStep g T) (hT' : K.IsStep g T')
    (η : K.gen r ⋙ T ⟶ K.gen r ⋙ T') : ∃! θ : T ⟶ T', Functor.whiskerLeft (K.gen r) θ = η := by
  have h (j : Fin l) := existsUnique_whiskerLeft_pi_small (pairwise_disjoint_fibre r) (K.isKelly r)
    (hT j) (hT' j) (Functor.whiskerRight η (Pi.eval _ j))
  choose θ hθ hθ' using h
  exact ⟨NatTrans.pi' θ, NatTrans.ext (funext fun a => funext fun j => NatTrans.congr_app (hθ j) a),
    fun θ' h => NatTrans.ext (funext fun a => funext fun j => NatTrans.congr_app
      (hθ' j (Functor.whiskerRight θ' (Pi.eval _ j)) (h ▸ rfl)) a)⟩

/-- There is a functor over every map that keeps the products of objects. -/
theorem exists_isStep {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) :
    ∃ T : K.Fam r ⥤ K.Fam (r ≫ g), K.IsStep g T ∧ Nonempty (K.gen r ⋙ T ≅ K.gen (r ≫ g)) := by
  have h (j : Fin l) := exists_extension_pi_small (pairwise_disjoint_fibre r) (K.isKelly r)
    (R := {i | g.hom.toFun i.succ = j.succ}) (T := K.box (r ≫ g) j) (by
      rw [iUnion_fibre]
      exact (K.isKelly (r ≫ g) j).isMultiRex)
  choose T hT e using h
  exact ⟨Functor.pi' T, hT, ⟨NatIso.pi' fun j => (e j).some⟩⟩

end FurtherProofs.CatC.FibreProducts
