/-
The boundary circles of the parabolic annuli in a manifold that is one Seifert piece.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.SeifertSquare

/-!
# The parabolic annuli of a Seifert manifold

Closures of unions of fibres are unions of fibres.  So, when the whole manifold is a Seifert
piece, a fibre at a boundary circle of a parabolic annulus stays in the circles bounding the
annuli and is that circle: some loop in a fibre has a non-trivial word.

## Main results

* `SkeinStructure.Guts.mem_closure_of_fibre`: closures of unions of fibres are unions of fibres.
* `SkeinStructure.Guts.DiscSystem.exists_loop_of_seifert_univ`.
-/

open Set Topology Filter Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The closure of a union of fibres is a union of fibres. -/
theorem mem_closure_of_fibre {Y : Type*} [TopologicalSpace Y] (S : SeifertFibration Y) {U : Set Y}
    (hU : ∀ a b, S.fibres.r a b → a ∈ U → b ∈ U) {y y' : Y} (h : S.fibres.r y y')
    (hy : y ∈ closure U) : y' ∈ closure U := by
  have hclass : {b | S.fibres.r y b} ∈ S.fibres.classes := by
    convert S.fibres.mem_classes y using 1
    ext b
    exact ⟨S.fibres.symm', S.fibres.symm'⟩
  obtain ⟨N, p, q, e, hN, -, -, -, hcomap⟩ := S.exists_fibredSolidTorus _ hclass
  have hyN : N ∈ 𝓝 y := nhds_le_nhdsSet (show y ∈ {b | S.fibres.r y b} from S.fibres.refl' y) hN
  let a : N := ⟨y, mem_of_mem_nhds hyN⟩
  let a' : N := ⟨y', mem_of_mem_nhds (nhds_le_nhdsSet (show y' ∈ {b | S.fibres.r y b} from h) hN)⟩
  have h' : (Setoid.comap e (fibredSolidTorus p q)).r a a' := by
    rw [← hcomap]
    exact h
  obtain ⟨θ, hθ1, hθ2⟩ := h'
  let move : C(N, Y) := ⟨fun b => (e.symm (orbitPoint p q θ (e b))).1, by
    unfold orbitPoint
    fun_prop⟩
  have hmove : move a = y' := by
    show (e.symm (orbitPoint p q θ (e a))).1 = _
    rw [show orbitPoint p q θ (e a) = e a' from Prod.ext (Subtype.ext hθ1.symm) hθ2.symm,
      e.symm_apply_apply]
  have hrel : ∀ b : N, S.fibres.r b (move b) := fun b => by
    have hb : (Setoid.comap e (fibredSolidTorus p q)).r b (e.symm (orbitPoint p q θ (e b))) :=
      ⟨θ, by simp [orbitPoint], by simp [orbitPoint]⟩
    rw [← hcomap] at hb
    exact hb
  have ha : a ∈ closure (Subtype.val ⁻¹' U : Set N) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe]
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨z, ⟨hzV, hzN⟩, hzU⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hV hyN)
    exact ⟨z, hzV, hzN, hzU⟩
  exact hmove ▸ map_mem_closure move.continuous ha fun b hb => hU _ _ (hrel b) hb

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- When the whole manifold is a Seifert piece and has a parabolic point, some loop in a fibre
has a non-trivial word. -/
theorem exists_loop_of_seifert_univ [PathConnectedSpace X] (hX : IsPared P)
    (hpar : (parabolic P).Nonempty) (S : SeifertFibration ↥(univ : Set X))
    (hS : ∀ x y : ↥(univ : Set X), S.fibres.r x y → ((x : X) ∈ P → (y : X) ∈ P) ∧
      ((x : X) ∈ frontier univ → (y : X) ∈ frontier univ) ∧
      ((x : X) ∈ TopManifold.boundary 3 X → (y : X) ∈ TopManifold.boundary 3 X)) :
    ∃ y : ↥(univ : Set X), ∃ δ : Path y y, (∀ t, S.fibres.r y (δ t)) ∧
      D.word (δ.map continuous_subtype_val) ≠ 1 := by
  classical
  obtain ⟨kA, A, hA, hAd, hAeq, hAP, hAinj, -⟩ := hX.exists_annuli
  let K : Fin kA × Bool → C(Circle, X) := fun i =>
    (A i.1).comp ⟨fun z => (z, if i.2 then 1 else 0), by fun_prop⟩
  have hK : ∀ i, Function.Injective (K i) := fun i z z' h =>
    congrArg Prod.fst ((hA i.1).injective h)
  have hKd : Pairwise fun i j => Disjoint (range (K i)) (range (K j)) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ hne'
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    by_cases hii : i = i'
    · subst hii
      have := congrArg Prod.snd ((hA i).injective hw)
      refine hne' (Prod.ext rfl ?_)
      cases b <;> cases b'
      exacts [rfl, absurd this one_ne_zero, absurd this zero_ne_one, rfl]
    · exact disjoint_left.1 (hAd hii) (mem_range_self _) ⟨_, hw⟩
  obtain ⟨a₀, ha₀⟩ := hpar
  obtain ⟨i, -⟩ := mem_iUnion.1 (hAeq.subset ha₀)
  let y : ↥(univ : Set X) := ⟨A i (1, 0), mem_univ _⟩
  have hclass : {b | S.fibres.r y b} ∈ S.fibres.classes := by
    convert S.fibres.mem_classes y using 1
    ext b
    exact ⟨S.fibres.symm', S.fibres.symm'⟩
  obtain ⟨ρ⟩ := S.isCircle _ hclass
  let f : C(Circle, X) := ⟨fun z => ((ρ.symm z).1 : X), by fun_prop⟩
  have hf : Function.Injective f := fun z z' e =>
    ρ.symm.injective (Subtype.ext (Subtype.ext e))
  have hsat : ∀ a b : ↥(univ : Set X), S.fibres.r a b →
      (a : X) ∈ TopManifold.boundary 3 X \ P → (b : X) ∈ TopManifold.boundary 3 X \ P :=
    fun a b hab ha => ⟨(hS a b hab).2.2 ha.1, fun hb => ha.2 ((hS b a (S.fibres.symm' hab)).1 hb)⟩
  have hcl : ∀ a : ↥(univ : Set X), a ∈ closure (Subtype.val ⁻¹' (TopManifold.boundary 3 X \ P)) ↔
      (a : X) ∈ parabolic P := fun a => by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe,
      univ_inter]
    rfl
  have hsub : range f ⊆ ⋃ i, range (K i) := by
    rintro _ ⟨z, rfl⟩
    have hzP : f z ∈ P := (hS y _ (ρ.symm z).2).1 ((hAP i (1, 0)).2 (Or.inl rfl))
    have hzp : f z ∈ parabolic P := (hcl _).1 (mem_closure_of_fibre S hsat (ρ.symm z).2
      ((hcl y).2 (hAeq.symm.subset (mem_iUnion.2 ⟨i, mem_range_self _⟩))))
    obtain ⟨i', ⟨w', u'⟩, hu'⟩ := mem_iUnion.1 (hAeq.subset hzp)
    rcases (hAP i' (w', u')).1 (hu' ▸ hzP) with h | h <;> simp only at h <;> subst h
    exacts [mem_iUnion.2 ⟨(i', false), w', hu'⟩, mem_iUnion.2 ⟨(i', true), w', hu'⟩]
  obtain ⟨i', hi'⟩ := exists_range_eq_of_subset_circles K hK hKd f hf hsub
  have hyf : A i (1, 0) ∈ range f := ⟨ρ ⟨y, S.fibres.refl' y⟩, by simp [f, y]⟩
  obtain rfl : i' = (i, false) := by
    by_contra hne'
    exact disjoint_left.1 (hKd hne') (hi' ▸ hyf) ⟨1, rfl⟩
  have hcirc : ∀ z : Circle, S.fibres.r y ⟨A i (z, 0), mem_univ _⟩ := fun z => by
    obtain ⟨w, hw⟩ : K (i, false) z ∈ range f := hi'.symm ▸ mem_range_self z
    rw [show (⟨A i (z, 0), mem_univ _⟩ : ↥(univ : Set X)) = (ρ.symm w).1 from
      Subtype.ext (by show A i (z, 0) = f w; rw [hw]; simp [K])]
    exact (ρ.symm w).2
  let δ : Path y y :=
    { toFun := fun t => ⟨A i (Circle.exp (2 * π * t), 0), mem_univ _⟩
      continuous_toFun := ((A i).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [y])
      target' := Subtype.ext (by simp [y]) }
  exact ⟨y, δ, fun t => hcirc _,
    word_circle_ne_one (c := A i) (hA i) (hAinj i) 0 _ fun t => rfl⟩

end DiscSystem

end SkeinStructure.Guts

end
