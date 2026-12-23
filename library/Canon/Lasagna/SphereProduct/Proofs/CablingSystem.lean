/-
The cabling system of a framed link in `KhR₂` has its operators.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.AnnulusDots
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornCommute
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Exchange
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Operators
import Canon.Lemmas.Lasagna.CablingSystem.Colimit
import Canon.Lemmas.FurtherNotions.Models.Shapes.PointDot

/-!
# The operators of the cabling system

Where the braid cobordisms act through permutations, the maps of bare and dotted annuli and the
sums of dots descend to the symmetrised cables and satisfy the relations of `CablingOperators`
for `KhR₂`.  So the cabling system has all its maps, and a vanishing cabled homology makes it
null.

Route: the sums of dots take the place of the unoriented symmetrisation of Sullivan–Zhang.

## Main results

* `Lasagna.exists_cablingOperators`, `Lasagna.nonempty_cablingOperators`: the operators.
* `Lasagna.exists_isCablingMap_of_isKhRTwo`: the maps of the system.
* `Lasagna.exists_killing_of_isKhRTwo`: with zero cabled homology, every class is killed.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

open SymmetrizedCable

variable {F : Type} [Field F] [CharZero F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L}

omit [CharZero F] in
/-- Endomorphisms of all symmetrised cables together agree when they agree on classes. -/
theorem cableClasses_ext {P Q : Module.End F (CableClasses A T)}
    (h : ∀ k v, P (DirectSum.of _ k (mk A T k v)) = Q (DirectSum.of _ k (mk A T k v))) : P = Q := by
  refine DirectSum.linearMap_ext F fun k => LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (Submodule.span F (cableBraidRelators A T k)) w
  exact h k v

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {p : ℤ × ℤ}

omit [CharZero F] in
/-- A dot on the new pair absorbed by the exchange of two annuli born along one component. -/
theorem mk_strandDot_bareMap_bareMap (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hp : Even p.1) (x : A.space roundUnknot p) (v : ⨁ d, A.space (cable T k) d) :
    mk A T _ (A.strandDot T (Strand.newPos (addPair k i) i) x
        (A.bareMap T (addPair k i) i (A.bareMap T k i v))) =
      mk A T _ (A.strandDot T (Strand.old i (Strand.newPos k i)) x
        (A.bareMap T (addPair k i) i (A.bareMap T k i v))) := by
  obtain ⟨h₁, h₁'⟩ := Shape.half_endWidth_mem T k i
  obtain ⟨h₂, h₂'⟩ := Shape.half_endWidth_mem T (addPair k i) i
  set ε := min (Shape.endWidth T k i / 2) (Shape.endWidth T (addPair k i) i / 2)
  have hε0 : 0 < ε := lt_min h₁ h₂
  have hεk : ε < Shape.endWidth T k i := (min_le_left _ _).trans_lt h₁'
  have hεk' : ε < Shape.endWidth T (addPair k i) i := (min_le_right _ _).trans_lt h₂'
  have hε4 : ε < 1 / 4 := hεk.trans_le (Shape.endWidth_spec T k i).2
  obtain ⟨B₁, hB₁, sB₁⟩ := Shape.exists_bareLayer T k i hε0 hε4
  obtain ⟨B₂, hB₂, sB₂⟩ := Shape.exists_bareLayer T (addPair k i) i hε0 hε4
  obtain ⟨D, hD, sD⟩ := Shape.exists_twoBornLayer T k i i (r := 1 / 4) (c := 1 / 2) (c' := 1)
    (by norm_num) hε0 hε4 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hDD : A.totalMap D = A.bareMap T (addPair k i) i ∘ₗ A.bareMap T k i := by
    rw [A.totalMap_comp B₁ B₂ D hB₁ hB₂ (fun x => by rw [hD]; norm_num) sB₁ sB₂ sD
      (Shape.stack_bare k i i hε0 hε4).symm, A.totalMap_eq_bareMap ⟨hε0, hεk⟩ B₁ hB₁ sB₁,
      A.totalMap_eq_bareMap ⟨hε0, hεk'⟩ B₂ hB₂ sB₂]
  rw [← union_assoc] at sD
  obtain ⟨b, E, hE, ⟨⟨hσ, -⟩, -, -⟩, habs⟩ := A.exists_exchange ⟨hε0, hε4⟩ D hD sD
  obtain ⟨b', E', hb', hE', hdot⟩ := A.exists_braid_strandDot (T := T) b.perm
  have hmap := LinearMap.congr_fun (hdot (Strand.old i (Strand.newPos k i)) hp x) (A.totalMap D v)
  rw [hσ, LinearMap.comp_apply, LinearMap.comp_apply,
    Theory.totalMap_eq_of_perm (hfac _) hE' hE hb', ← LinearMap.comp_apply (A.totalMap E)
      (A.totalMap D), habs, hDD, LinearMap.comp_apply] at hmap
  rw [← hmap, ← LinearMap.comp_apply (mk A T _), mk_comp_totalMap hE]

variable (A T)

/-- **The operators of the cabling system** in `KhR₂` are those induced by the bare annuli, the
dots on their new strands and the sums of dots, for the class `x` of a dot. -/
theorem exists_cablingOperators (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) :
    ∃ O : CablingOperators A T, ∀ i k,
      O.born i k = descend (A.strandDot T (Strand.newPos k i) x ∘ₗ A.bareMap T k i) ∧
      O.bare i k = descend (A.bareMap T k i) ∧ O.dot i k = descend (A.dotSum T k i true x) := by
  have hp : Even ((0, ((2 : ℕ) : ℤ) - 1) : ℤ × ℤ).1 := Even.zero
  let born : ∀ (i : Fin m) k, SymmetrizedCable A T k →ₗ[F] SymmetrizedCable A T (addPair k i) :=
    fun i k => descend (A.strandDot T (Strand.newPos k i) x ∘ₗ A.bareMap T k i)
  have hborn : ∀ i k v, born i k (mk A T k v) =
      mk A T _ (A.strandDot T (Strand.newPos k i) x (A.bareMap T k i v)) := fun i k v =>
    descend_mk (hfac k) (A.isEquivariant_strandDot_bareMap hfac i hp x) v
  let bare : ∀ (i : Fin m) k, SymmetrizedCable A T k →ₗ[F] SymmetrizedCable A T (addPair k i) :=
    fun i k => descend (A.bareMap T k i)
  have hbare : ∀ i k v, bare i k (mk A T k v) = mk A T _ (A.bareMap T k i v) := fun i k v =>
    descend_mk (hfac k) (A.isEquivariant_bareMap i) v
  let dot : ∀ (_ : Fin m) k, SymmetrizedCable A T k →ₗ[F] SymmetrizedCable A T k :=
    fun i k => descend (A.dotSum T k i true x)
  have hdot : ∀ i k v, dot i k (mk A T k v) = mk A T k (A.dotSum T k i true x v) := fun i k v =>
    descend_mk (hfac k) (A.isEquivariant_dotSum i true hp x) v
  have hannulus : ∀ {i : Fin m} {k}
      {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (addPair k i))}, E.IsDottedAnnulus T i → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      born i k (mk A T k (DirectSum.of _ d v)) =
        mk A T _ (A.dotMap E x (DirectSum.of (fun q => A.space (cable T k) q) d v)) := by
    intro i k E hE d v
    rw [hborn, A.dotMap_eq_strandDot_comp_bareMap hE hp x]
    rfl
  have hthrough : ∀ (i j : Fin m) k v,
      A.bareMap T (addPair k j) i (A.strandDot T (Strand.newPos k j) x (A.bareMap T k j v)) =
        A.strandDot T (Strand.old i (Strand.newPos k j)) x
          (A.bareMap T (addPair k j) i (A.bareMap T k j v)) := fun i j k v =>
    LinearMap.congr_fun (A.bareMap_comp_strandDot i (Strand.newPos k j) hp x) _
  refine ⟨⟨born, bare, dot, fun i k => ?_, fun i k E y hy hE d v => ?_,
    fun i k E j y hj hE d v => ?_, fun i j hij => ?_, fun i j => ?_, fun i j hij => ?_,
    fun i j => ?_, fun i j => ?_, fun i k v => ?_⟩, fun i k => ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
    refine ⟨E, x, hx, hE, fun d v => ?_⟩
    rw [hannulus hE, Theory.dotMap_of]
    congr 3
  · rw [hannulus hE, Theory.isDot_unique hA.hasUnlinkValues hx hy, Theory.dotMap_of]
    congr 3
  · obtain ⟨c, hc⟩ := Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE
      (show j < 1 by norm_num at hj; exact hj) y
    refine ⟨c • mk A T k (DirectSum.of (fun q => A.space (cable T k) q) d v), ?_⟩
    rw [map_smul, hbare, ← map_smul, ← LinearMap.smul_apply, ← hc, Theory.dotMap_of]
    congr 3
  · refine cableClasses_ext fun k v => ?_
    simp only [Module.End.mul_apply, raiseMap_of, hborn]
    exact congrArg (fun q : Σ l, ⨁ d, A.space (cable T l) d =>
      DirectSum.of (fun l => SymmetrizedCable A T l) q.1 (mk A T q.1 q.2))
      (A.strandDot_bareMap_comm T hp x hij k v)
  · refine cableClasses_ext fun k v => ?_
    simp only [Module.End.mul_apply, raiseMap_of, hborn, hbare, hthrough]
    rcases eq_or_ne i j with rfl | hij
    · rw [mk_strandDot_bareMap_bareMap k i hfac hp x v]
    let Φ : (Σ l, ⨁ d, A.space (cable T l) d) → CableClasses A T := fun q =>
      DirectSum.of _ q.1 (mk A T q.1 (A.pointDot T q.1 i (Strand.newPos k i).point x q.2))
    have key := congrArg Φ (A.bareMap_bareMap_of_ne T k hij v)
    have e₁ : A.pointDot T (addPair (addPair k j) i) i (Strand.newPos k i).point x =
        A.strandDot T (Strand.newPos (addPair k j) i) x := by
      rw [← point_newPos_addPair hij, ← A.pointDot_point]
      rfl
    have e₃ : A.pointDot T (addPair (addPair k i) j) i (Strand.newPos k i).point x =
        A.strandDot T (Strand.old j (Strand.newPos k i)) x := by
      rw [← A.pointDot_point, Strand.point_old]
      rfl
    simp only [Φ, e₁, e₃] at key
    exact key
  · refine cableClasses_ext fun k v => ?_
    simp only [Module.End.mul_apply, raiseMap_of, hbare]
    exact congrArg (fun q : Σ l, ⨁ d, A.space (cable T l) d =>
      DirectSum.of (fun l => SymmetrizedCable A T l) q.1 (mk A T q.1 q.2))
      (A.bareMap_bareMap_of_ne T k hij v)
  · refine cableClasses_ext fun k v => ?_
    simp only [Module.End.mul_apply, raiseMap_of, levelMap_of, hborn, hdot]
    congr 2
    have hc : Commute (A.dotSum T (addPair k j) i true x) (A.strandDot T (Strand.newPos k j) x) :=
      A.commute_dotSum i true hp x _
    have hsq := LinearMap.congr_fun
      (A.strandDot_strandDot hA.hasUnlinkValues (Strand.newPos k j) x x) (A.bareMap T k j v)
    rw [← Module.End.mul_apply (A.dotSum T (addPair k j) i true x), hc.eq, Module.End.mul_apply,
      ← LinearMap.comp_apply (A.dotSum T (addPair k j) i true x),
      A.dotSum_comp_bareMap i j true hp x,
      LinearMap.add_apply, map_add, LinearMap.comp_apply]
    rw [add_eq_left]
    split_ifs
    · exact hsq
    · simp
  · refine cableClasses_ext fun k v => ?_
    have hkey := LinearMap.congr_fun (A.dotSum_comp_bareMap (T := T) (k := k) i j true hp x) v
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hkey
    rcases eq_or_ne i j with rfl | hij
    · simp only [LinearMap.add_apply, Module.End.mul_apply, raiseMap_of, levelMap_of, hbare,
        hdot, hborn, hkey, ↓reduceIte, LinearMap.comp_apply, map_add]
    · simp only [Module.End.mul_apply, raiseMap_of, levelMap_of, hbare,
        hdot, hkey, if_neg hij, LinearMap.zero_apply, add_zero]
  · obtain ⟨n, hn⟩ := A.isNilpotent_dotSum hA k i true x
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (Submodule.span F (cableBraidRelators A T k)) v
    refine ⟨n, ?_⟩
    show (dot i k)^[n] (mk A T k u) = 0
    have hsemi : Function.Semiconj (mk A T k) (A.dotSum T k i true x) (dot i k) := fun w =>
      (hdot i k w).symm
    rw [← (hsemi.iterate_right n).eq, ← Module.End.coe_pow, hn, LinearMap.zero_apply, map_zero]

/-- **The operators of the cabling system exist** in `KhR₂`. -/
theorem nonempty_cablingOperators (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) : Nonempty (CablingOperators A T) :=
  let ⟨_, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  let ⟨O, _⟩ := exists_cablingOperators A T hA hfac hx
  ⟨O⟩

/-- **The maps of the cabling system exist** in `KhR₂`. -/
theorem exists_isCablingMap_of_isKhRTwo (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (c : (Fin m → ℕ) × (Fin m → ℕ))
    (r : Fin m → ℕ) :
    ∃ f : SymmetrizedCable A T c →ₗ[F] SymmetrizedCable A T (c.1 + r, c.2 + r),
      IsAnnulusComposite f :=
  (nonempty_cablingOperators A T hA hfac).elim fun O => O.exists_isCablingMap c r

/-- **With zero cabled homology the cabling system is null** in `KhR₂`. -/
theorem exists_killing_of_isKhRTwo (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (h : ∀ α : Fin m → ℤ, Subsingleton (CabledHomology A T α))
    (c : (Fin m → ℕ) × (Fin m → ℕ)) (v : SymmetrizedCable A T c) :
    ∃ (c' : (Fin m → ℕ) × (Fin m → ℕ))
      (f : SymmetrizedCable A T c →ₗ[F] SymmetrizedCable A T c'), IsAnnulusComposite f ∧ f v = 0 :=
  (nonempty_cablingOperators A T hA hfac).elim fun O => O.exists_killing h c v

end Lasagna

end
