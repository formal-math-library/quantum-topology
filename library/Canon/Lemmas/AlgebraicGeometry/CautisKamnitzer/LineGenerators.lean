/-
Generators of the line bundles on the charts and on closed loci.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Splitting
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FixedPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCrossFunctions
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientFree

/-!
# Generators of the line bundles

On the charts of a word the line bundle `E` and its dual are free on one section, which has the
weight of the new basis vector or the opposite one.  Its class generates the restriction to a locus
in a product.

## Main results

* `CautisKamnitzer.exists_isFreeOn_lineData_word`
* `CautisKamnitzer.exists_generator_restrictToLocus`
* `CautisKamnitzer.not_isZero_twist_restrictToLocus_unit`
* `CautisKamnitzer.exists_generator_diagonalSheaf`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

open scoped Matrix

namespace CautisKamnitzer

open Chain

variable {N n a b : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **On the charts of a word the data of `E` and of its dual are split** by one vector and one
form. -/
theorem exists_isFreeOn_lineData_word (i : Fin n) {U : ChartSet n} {v : Fin n → Fin 2}
    (hv : v ∈ U.1) :
    ∃ g c, (lineData hn d w i).IsFreeOn U
        (torusWeight d w (wordFrame hn v i.succ (Fin.last i))) g c ∧
      (dualLineData hn d w i).IsFreeOn U
        (-torusWeight d w (wordFrame hn v i.succ (Fin.last i))) c g := by
  obtain ⟨g, c, hg, hc, h⟩ := exists_splitting (isWeight_neg_torusWeight d w)
    (chartCoaction_spec hn d w U).1
    ((isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem _ hv)) i
  have h₀ := h _ (RingHom.id (chartOverlap hn U))
  rw [map_id] at h₀
  obtain ⟨hgm, hone, hcm, -⟩ := h₀
  have hg' (x) : g x ∈ LaurentCoaction.piece (chartCoaction hn d w U)
      (torusWeight d w (wordFrame hn v i.succ (Fin.last i)) - torusWeight d w x) := by
    have := hg x
    rw [neg_sub_neg] at this
    exact this
  have hc' (x) : c x ∈ LaurentCoaction.piece (chartCoaction hn d w U)
      (torusWeight d w x - torusWeight d w (wordFrame hn v i.succ (Fin.last i))) := by
    have := hc x
    rw [neg_sub_neg] at this
    exact this
  refine ⟨g, c, ⟨hgm, hg', hc', hone, fun V hUV => ?_⟩,
    ⟨hcm, fun x => ?_, fun x => ?_, (dotProduct_comm g c).trans hone, fun V hUV => ?_⟩⟩
  · have h' := h _ (chartRes hn hUV).toRingHom
    rw [map_chartRes hn hUV] at h'
    exact ⟨h'.2.2.2, h'.2.2.1⟩
  · rw [show -torusWeight d w (wordFrame hn v i.succ (Fin.last i)) - (dualLineData hn d w i).exp x =
      torusWeight d w x - torusWeight d w (wordFrame hn v i.succ (Fin.last i)) by
        simp only [dualLineData]; ring]
    exact hc' x
  · rw [show (dualLineData hn d w i).exp x - -torusWeight d w (wordFrame hn v i.succ (Fin.last i)) =
      torusWeight d w (wordFrame hn v i.succ (Fin.last i)) - torusWeight d w x by
        simp only [dualLineData]; ring]
    exact hg' x
  · have h' := h _ (chartRes hn hUV).toRingHom
    rw [map_chartRes hn hUV] at h'
    exact splitting_forms h'.1 h'.2.2.2

variable {d w} {ha : a ≤ N} {hb : b ≤ N}

/-- **The class of a free generator generates on a locus.** -/
theorem exists_generator_restrictToLocus {ι : Type} [Fintype ι] (Rel : ChainRelation N a N b)
    {S : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient ι}
    {U : ChartSet a × ChartSet b} {m : ℤ} {g c} (hS : S.IsFreeOn U m g c) :
    ∃ x : (restrictToLocus d w ha hb Rel S).toModule.obj.obj (⟨U, m⟩ : Site _), ∀ l : ℤ,
      Function.Surjective fun f : (⟨U, m⟩ : Site _) ⟶ ⟨U, l⟩ =>
        (restrictToLocus d w ha hb Rel S).toModule.obj.map f x := by
  obtain ⟨x, hx⟩ := hS.exists_generator_restrictTo (locusIdeal ha hb Rel)
    fun h x hx => res_mem_locusIdeal ha hb Rel h x hx
  exact ⟨x, fun l => (hx ⟨U, l⟩ le_rfl).1⟩

/-- **The structure sheaf of a locus that contains the diagonal is not zero**, nor is a twist. -/
theorem not_isZero_twist_restrictToLocus_unit {hn : n ≤ N} {Rel : ChainRelation N n N n}
    (h : ∀ L : Chain ℂ N n, Rel ℂ L L) (k : ℤ) :
    ¬ IsZero ((GradedRingDiagram.twist _ k).obj
      (restrictToLocus d w hn hn Rel (Subquotient.unit _)).toModule) := fun h0 => by
  obtain ⟨L, hL, -⟩ := exists_word_point hn 0
  let U : ChartSet n := ⟨{0}, Finset.singleton_nonempty _⟩
  have hs : ∀ s ∈ chartFrames hn U, L.IsFramedBy s := fun s hs => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    rwa [Finset.mem_singleton.1 hv]
  obtain ⟨φ, h₁, h₂⟩ := exists_hasChains_of_isFramedBy (U, U) hs hs
  let X := (chartDiagram hn d w).prod (chartDiagram hn d w)
  obtain ⟨x, hx⟩ := (Subquotient.isFreeOn_unit (X := X) (U, U)).exists_generator_restrictTo
    (locusIdeal hn hn Rel) fun h x hx => res_mem_locusIdeal hn hn Rel h x hx
  have hz : Subsingleton ((restrictToLocus d w hn hn Rel (Subquotient.unit _)).toModule.obj.obj
      (⟨(U, U), k - k⟩ : X.Site)) := ModuleCat.subsingleton_of_isZero
    ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj (⟨(U, U), k⟩ : X.Site)).map_isZero h0)
  rw [sub_self] at hz
  refine one_ne_zero ((map_one φ).symm.trans
    (((hx ⟨(U, U), 0⟩ le_rfl).2 (𝟙 _)).1 (hz.elim _ _) ℂ φ ?_))
  rw [h₁, h₂]
  exact h L

/-- Pairing two vectors of functions adds their weights. -/
theorem dotProduct_mem_piece {P ι : Type} [Preorder P] [Fintype ι] {X : GradedRingDiagram P} {U : P}
    {a b : ι → X.ring U} {e : ι → ℤ} {t t' : ℤ} (ha : ∀ x, a x ∈ X.piece U (e x - t))
    (hb : ∀ x, b x ∈ X.piece U (t' - e x)) : a ⬝ᵥ b ∈ X.piece U (t' - t) := sum_mem fun x _ => by
  rw [show t' - t = (e x - t) + (t' - e x) by ring]
  exact mul_mem_piece (ha x) (hb x)

/-- Two splittings of one step have inverse transition functions. -/
theorem mul_eq_one_of_splittings {A ι : Type} [CommRing A] [Fintype ι] {S T : Submodule A (ι → A)}
    {g c g' c' : ι → A} (h : ∀ v ∈ T, v - (c ⬝ᵥ v) • g ∈ S) (hg' : g' ∈ T) (h1 : c' ⬝ᵥ g' = 1)
    (h0 : ∀ v ∈ S, c' ⬝ᵥ v = 0) : (c ⬝ᵥ g') * (c' ⬝ᵥ g) = 1 := by
  have := h0 _ (h _ hg')
  rw [dotProduct_sub, dotProduct_smul, h1, sub_eq_zero] at this
  exact this.symm

/-- **On the charts of two words the sheaf of the diagonal has a second generator**: the function
that compares the bases of a line bundle. -/
theorem exists_generator_diagonalSheaf (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin n)
    {U : ChartSet n × ChartSet n} {v v' : Fin n → Fin 2} (hv : v ∈ U.1.1) (hv' : v' ∈ U.2.1) {m : ℤ}
    (hm : m = torusWeight d w (wordFrame hn v' i.succ (Fin.last i)) -
      torusWeight d w (wordFrame hn v i.succ (Fin.last i))) :
    ∃ x : (diagonalSheaf hn d w).obj.obj (⟨U, m⟩ : Site _), ∀ l : ℤ, Function.Surjective
      fun f : (⟨U, m⟩ : Site _) ⟶ ⟨U, l⟩ => (diagonalSheaf hn d w).obj.map f x := by
  let X := chartDiagram hn d w
  obtain ⟨g, c, hg, hc, h⟩ := exists_splitting (isWeight_neg_torusWeight d w)
    (chartCoaction_spec hn d w U.1).1 ((isUniversalFor_chartChain hn U.1).1 _
      (Finset.mem_image_of_mem _ hv)) i
  obtain ⟨g', c', hg', hc', h'⟩ := exists_splitting (isWeight_neg_torusWeight d w)
    (chartCoaction_spec hn d w U.2).1 ((isUniversalFor_chartChain hn U.2).1 _
      (Finset.mem_image_of_mem _ hv')) i
  simp_rw [neg_sub_neg] at hg hc hg' hc'
  let p := Map.fst X X
  let q := Map.snd X X
  let u := (p.app U ∘ c) ⬝ᵥ (q.app U ∘ g')
  let u' := (q.app U ∘ c') ⬝ᵥ (p.app U ∘ g)
  have hu : u ∈ (X.prod X).piece U m := hm ▸
    dotProduct_mem_piece (fun x => p.app_mem_piece (hc x)) fun x => q.app_mem_piece (hg' x)
  have hu' : u' ∈ (X.prod X).piece U (-m) := by
    rw [hm, neg_sub]
    exact dotProduct_mem_piece (fun x => q.app_mem_piece (hc' x)) fun x => p.app_mem_piece (hg x)
  have h1 : u * u' - 1 ∈ locusIdeal hn hn (fun _ _ M M' => M = M') U := fun A _ _ φ hφ => by
    have hF := h A (φ.comp Algebra.TensorProduct.includeLeft).toRingHom
    have hG := h' A (φ.comp Algebra.TensorProduct.includeRight).toRingHom
    rw [← show (chartChain hn U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom =
      (chartChain hn U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom from hφ] at hG
    have := mul_eq_one_of_splittings hF.2.2.2 hG.1 hG.2.1 hG.2.2.1
    let φ' : (X.prod X).ring U →ₐ[ℂ] A := φ
    show φ' (u * u' - 1) = 0
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    refine Eq.trans ?_ this
    exact congrArg₂ (· * ·) (RingHom.map_dotProduct φ'.toRingHom _ _)
      (RingHom.map_dotProduct φ'.toRingHom _ _)
  clear_value u u'
  obtain ⟨x, hx⟩ := (Subquotient.isFreeOn_unit (X := X.prod X) U).exists_generator_restrictTo
    (locusIdeal hn hn fun _ _ M M' => M = M') fun h x hx => res_mem_locusIdeal hn hn _ h x hx
  let D : (X.prod X).Modules := diagonalSheaf hn d w
  let a : (⟨U, 0⟩ : (X.prod X).Site) ⟶ ⟨U, m⟩ :=
    ⟨u, (sub_zero m).symm ▸ hu, fun hn => absurd le_rfl hn⟩
  refine ⟨D.obj.map a x, fun l y => ?_⟩
  obtain ⟨f, rfl⟩ := (hx ⟨U, l⟩ le_rfl).1 y
  let b : (⟨U, m⟩ : (X.prod X).Site) ⟶ ⟨U, l⟩ :=
    ⟨f.1 * u', by
      have := mul_mem_piece f.2.1 hu'
      rwa [sub_zero, ← sub_eq_add_neg] at this, fun hn => absurd le_rfl hn⟩
  refine ⟨b, ?_⟩
  have h2 : D.obj.map ((-1 : ℂ) • f + a ≫ b) x = 0 := ((hx ⟨U, l⟩ le_rfl).2 _).2 <| by
    show (-1 : ℂ) • f.1 + (a ≫ b).1 ∈ _
    rw [Subquotient.coe_comp_of_pos, neg_one_smul]
    have h2 : -f.1 + u * (f.1 * u') = f.1 * (u * u' - 1) := by ring
    exact h2 ▸ Ideal.mul_mem_left _ f.1 h1
  rw [D.property (-1 : ℂ) f (a ≫ b), D.obj.map_comp] at h2
  replace h2 : (-1 : ℂ) • D.obj.map f x + D.obj.map b (D.obj.map a x) = 0 := h2
  rw [neg_one_smul, neg_add_eq_zero] at h2
  exact h2.symm

end CautisKamnitzer

end
