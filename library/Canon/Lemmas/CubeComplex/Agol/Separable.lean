/-
Crossing separation makes quasiconvex subgroups separable.
-/
import Canon.Lemmas.CubeComplex.Agol.CrossingWalls
import Canon.Lemmas.CubeComplex.Agol.Special
import Canon.Lemmas.CubeComplex.Filling.PrepareCores
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Induction
import Canon.Lemmas.GroupTheory.DehnFilling.FiniteImage
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable

/-!
# From a separating quotient to separable quasiconvex subgroups

When finitely many moves and double cosets of hyperplane stabilisers can be kept out of a normal
subgroup that meets every hyperplane stabiliser in finite index, Agol's gluing gives a subgroup
of finite index with special action. So in a word-hyperbolic group all quasiconvex subgroups are
separable. Fillings give such separation when the stabilisers of hyperplanes have a fillable
property, so by induction on hyperplanes it is enough that separable quasiconvex subgroups
survive deep fillings.

## Main results

* `CubeComplex.Agol.HasCrossingSeparation.hasSeparableQuasiconvexSubgroups`
* `CubeComplex.Agol.hasCrossingSeparation_of_isFillable`
* `CubeComplex.Agol.hasSeparableQuasiconvexSubgroups_of_isFillable`
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- A word-hyperbolic group acting properly with finitely many orbits of vertices on a halfspace
system with crossing separation has separable quasiconvex subgroups. -/
theorem HasCrossingSeparation.hasSeparableQuasiconvexSubgroups [Nonempty V]
    [Finite (orbitRel.Quotient G V)] (h : HasCrossingSeparation G X)
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w) :
    Group.HasSeparableQuasiconvexSubgroups G := by
  obtain ⟨W, _, D, rfl, _, hcross, hadj, _, k, hk⟩ :=
    exists_crossingWalls X hstep hnext hstab hused h
  obtain ⟨H, hfin, hH⟩ := exists_finiteIndex_isSpecialAction hk
    ⟨hcross, fun hp hq hU hne => (hadj hp hq hU).resolve_left hne⟩ hused
  have : Finite (orbitRel.Quotient H V) := finite_quotient_of_finite_quotient_of_finite_quotient
  obtain ⟨S, hS, hgen, -⟩ := id hG
  obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hG hS hgen
  have hHqc : H.IsQuasiconvex S := by
    refine Subgroup.IsQuasiconvex.of_relIndex_ne_zero hgen hk (H := ⊤)
      (Subgroup.isQuasiconvex_of_walk_bound hk 0 fun a _ b _ =>
        (hk.1.exists_walk_length_eq_dist a b).imp fun l hl => ⟨hl, fun v _ => ⟨v, trivial, by simp⟩⟩)
      le_top ?_
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hqc : Group.HasSeparableQuasiconvexSubgroups H := fun T hT hTgen L hL =>
    hH.isSeparable_of_isQuasiconvex hnext (hHqc.isWordHyperbolic hG hgen hS) hT hTgen hL
  exact hqc.of_finiteIndex hG

/-- A group and hyperplane stabilisers with a fillable pair of properties give the separation of
crossings. -/
theorem hasCrossingSeparation_of_isFillable {Amb Good : ∀ (H : Type u) [Group H], Prop}
    (hfill : DehnFilling.IsFillable Amb Good) (hG : Group.IsWordHyperbolic G) (hamb : Amb G)
    [Finite (orbitRel.Quotient G V)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w)
    (hgood : ∀ p : P, Good (stabilizer G p)) : HasCrossingSeparation G X := by
  classical
  intro s t hs ht hs' ht'
  have := HalfspaceSystem.finite_orbits_hyperplanes (G := G) hstep hnext hused
  have hG' := hG
  obtain ⟨S, hS, hSg, -⟩ := hG'
  have hqc : ∀ p : P, (stabilizer G p).IsQuasiconvex S := fun p =>
    HalfspaceSystem.isQuasiconvex_stabilizer hG hstep hnext hstab (hused p) hS hSg
  obtain ⟨K, hK, hfin, hsep⟩ := DehnFilling.exists_normal_finite_image hfill hG hamb hS hSg
    hqc hgood
    (hs.toFinset.image (fun x => (x.1, x.1, x.2)) ∪ ht.toFinset) fun y hy a ha b hb hab => by
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        refine hs' x (hs.mem_toFinset.1 hx) ?_
        change a * b = x.2 at hab
        rw [← hab, mul_smul, mem_stabilizer_iff.1 hb, mem_stabilizer_iff.1 ha]
      · exact ht' y (ht.mem_toFinset.1 hy) a ha b hb hab.symm
  refine ⟨K, hK, fun p _ => hfin p, fun x hx k hk he => ?_, fun x hx h hh h' hh' k hk he =>
    hsep x (Finset.mem_union_right _ (ht.mem_toFinset.2 hx)) h hh h' hh' k hk he.symm⟩
  have ha : k⁻¹ * x.2 ∈ stabilizer G x.1 := by
    rw [mem_stabilizer_iff, mul_smul, ← he, inv_smul_smul]
  refine hsep (x.1, x.1, x.2)
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hs.mem_toFinset.2 hx, rfl⟩))
    (k⁻¹ * x.2) ha 1 (one_mem _) ((k⁻¹ * x.2)⁻¹ * k * (k⁻¹ * x.2))
    (by simpa using hK.conj_mem k hk (k⁻¹ * x.2)⁻¹) ?_
  group

/-- **Agol's theorem, from the deep fillings**: if groups of halfspace systems have the first
property of a fillable pair and separable quasiconvex subgroups give them the second, every
word-hyperbolic group acting properly and cofinitely on a halfspace system has separable
quasiconvex subgroups. -/
theorem hasSeparableQuasiconvexSubgroups_of_isFillable
    {Amb Good : ∀ (H : Type u) [Group H], Prop} (hfill : DehnFilling.IsFillable Amb Good)
    (hamb : ∀ (H V P : Type u) [Group H] [MulAction H V] [MulAction H P]
      (Y : HalfspaceSystem V P), Group.IsWordHyperbolic H →
      (∀ (g : H) {v p w}, Y.Step v p w → Y.Step (g • v) (g • p) (g • w)) → Nonempty V →
      Finite (orbitRel.Quotient H V) → (∀ v, {p | ∃ w, Y.Step v p w}.Finite) →
      (∀ v : V, (stabilizer H v : Set H).Finite) → (∀ p, ∃ v w, Y.Step v p w) → Amb H)
    (hgood : ∀ (H V P : Type u) [Group H] [MulAction H V] [MulAction H P]
      (Y : HalfspaceSystem V P), Group.IsWordHyperbolic H →
      (∀ (g : H) {v p w}, Y.Step v p w → Y.Step (g • v) (g • p) (g • w)) → Nonempty V →
      Finite (orbitRel.Quotient H V) → (∀ v, {p | ∃ w, Y.Step v p w}.Finite) →
      (∀ v : V, (stabilizer H v : Set H).Finite) → (∀ p, ∃ v w, Y.Step v p w) →
      Group.HasSeparableQuasiconvexSubgroups H → Good H)
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) [Nonempty V]
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w) :
    Group.HasSeparableQuasiconvexSubgroups G :=
  (HalfspaceSystem.induction_on_hyperplanes
    (motive := fun H _ => Group.HasSeparableQuasiconvexSubgroups H ∧ Good H)
    (fun H V P _ _ _ Y hH hstep hne hfin hnext hstab hused ih => by
      have hsep := (hasCrossingSeparation_of_isFillable hfill hH
        (hamb H V P Y hH hstep hne hfin hnext hstab hused) hstep hnext hstab hused
        fun p => (ih p).2).hasSeparableQuasiconvexSubgroups hH hstep hnext hstab hused
      exact ⟨hsep, hgood H V P Y hH hstep hne hfin hnext hstab hused hsep⟩)
    X hG hstep hnext hstab hused).1

end CubeComplex.Agol
