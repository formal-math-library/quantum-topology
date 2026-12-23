import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.UniverseLift
import Canon.Lemmas.ComplementaryLemmas.NerveOperads.RelativeProduct
import Canon.Lemmas.InfinityCat.FinPointedArrows
import Canon.Lemmas.InfinityCat.LMInert

/-!
# The associative operad is an ∞-operad

Over pointed finite sets, the nerve of the category of maps with linearly ordered fibres is an
∞-operad, in every universe: inert maps have one lift each, and `⟨n⟩` is the product of `n` copies
of `⟨1⟩`.  So the inert maps form a simplicial subset of it.

## Main definitions and results

* `ComplementaryLemmas.LittleCubesTower.isInfinityOperad_assProj`: the associative operad.
* `ComplementaryLemmas.LittleCubesTower.inertToAss`: the inert maps in the associative operad.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace ComplementaryLemmas.LittleCubesTower

/-- A map with ordered fibres over an inert map is coCartesian over pointed finite sets. -/
theorem isCoCartesian_of_inert {a b : Assoc} (f : a ⟶ b)
    (hf : FinPointed.inert (Ass.toFinPointed.map f)) ⦃z : Assoc⦄ (g : a ⟶ z)
    (w : Ass.toFinPointed.obj b ⟶ Ass.toFinPointed.obj z)
    (hw : Ass.toFinPointed.map f ≫ w = Ass.toFinPointed.map g) :
    ∃! h : b ⟶ z, Ass.toFinPointed.map h = w ∧ f ≫ h = g := by
  obtain ⟨h, ⟨hh, hfh⟩, hu⟩ := LM.isCoCartesian_of_inert (Ass.toLM.map f) hf (Ass.toLM.map g) w hw
  refine ⟨LM.Hom.toAss h, ⟨hh, congrArg LM.Hom.toAss hfh⟩, fun k hk => ?_⟩
  exact congrArg LM.Hom.toAss (hu (Ass.toLM.map k) ⟨hk.1, by rw [← Functor.map_comp, hk.2]⟩)

/-- An inert map of pointed finite sets has exactly one lift to a map with ordered fibres. -/
theorem existsUnique_lift_of_inert {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n)
    (hα : FinPointed.inert α) : ∃! f : Ass.Hom m n, f.toFinPointed = α := by
  have h (j : Fin n) : ∃ i : Fin m, ∀ i', α.hom.toFun (some i') = some j ↔ i' = i := by
    obtain ⟨i, hi, hu⟩ := hα j
    cases i with
    | none => exact absurd (α.hom.map_point.symm.trans hi) (by simp)
    | some i =>
      exact ⟨i, fun i' => ⟨fun h => Option.some_injective _ (hu _ h), fun h => h ▸ hi⟩⟩
  choose s hs using h
  refine ⟨⟨α, fun j => [s j], fun _ => List.nodup_singleton _, fun i j => by
    rw [List.mem_singleton, hs]⟩, rfl, fun f hf => Ass.Hom.ext hf (funext fun j => ?_)⟩
  exact BMInert.eq_singleton_of_nodup (f.nodup j) (s j) fun i => by rw [f.mem_fibre, hf, hs]

/-- Over pointed finite sets, `⟨n⟩` is the product of `n` copies of `⟨1⟩`. -/
theorem existsUnique_of_proj {n : ℕ} (f : Fin n → Ass.Hom n 1)
    (hf : ∀ i, (f i).toFinPointed = FinPointed.proj n i) ⦃y : ℕ⦄
    (w : FinPointed.of y ⟶ FinPointed.of n) (g : Fin n → Ass.Hom y 1)
    (hg : ∀ i, w ≫ (f i).toFinPointed = (g i).toFinPointed) :
    ∃! h : Ass.Hom y n, h.toFinPointed = w ∧
      ∀ i, @CategoryStruct.comp Assoc _ (y : ℕ) (n : ℕ) (1 : ℕ) h (f i) = g i := by
  have hρ (i j : Fin n) : (FinPointed.proj n i).hom.toFun (some j) = some 0 ↔ j = i := by
    change (if j = i then some 0 else none) = some 0 ↔ j = i
    split_ifs with h <;> simp [h]
  have hfib (i : Fin n) : (f i).fibre 0 = [i] :=
    BMInert.eq_singleton_of_nodup ((f i).nodup 0) i fun j => by rw [(f i).mem_fibre, hf, hρ]
  have hcomp (h : Ass.Hom y n) (i : Fin n) :
      (@CategoryStruct.comp Assoc _ (y : ℕ) (n : ℕ) (1 : ℕ) h (f i)).fibre 0 = h.fibre i := by
    change ((f i).fibre 0).flatMap h.fibre = _
    rw [hfib, List.flatMap_singleton]
  refine ⟨⟨w, fun i => (g i).fibre 0, fun i => (g i).nodup 0, fun j i => ?_⟩, ⟨rfl, fun i =>
    Ass.Hom.ext (hg i) (funext fun j => ?_)⟩, fun h hh => Ass.Hom.ext hh.1 (funext fun i => ?_)⟩
  · rw [(g i).mem_fibre, ← hg i, hf i]
    change (FinPointed.proj n i).hom.toFun (w.hom.toFun (some j)) = _ ↔ _
    cases w.hom.toFun (some j) with
    | none =>
      rw [(FinPointed.proj n i).hom.map_point]
      simp
    | some k => rw [hρ, Option.some_inj]
  · rw [Subsingleton.elim j 0]
    exact hcomp _ i
  · exact (hcomp h i).symm.trans (congrArg (fun k : Ass.Hom y 1 => k.fibre 0) (hh.2 i))

/-- Every edge of the associative operad over an inert map is coCartesian. -/
theorem isCocartesianEdge_assProj {e : assNerve.{u} _⦋1⦌}
    (he : FinPointed.inert (assProj.app _ e).down.hom) : IsCocartesianEdge assProj e := by
  obtain ⟨e⟩ := e
  obtain ⟨m, n, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_uliftFunctor_nerveMap Ass.toFinPointed _ (isCoCartesian_of_inert f he)

/-- **The associative operad** is an ∞-operad. -/
theorem isInfinityOperad_assProj : SSet.IsInfinityOperad assProj.{u} := by
  have hval {m n : ℕ} (f : Ass.Hom m n) : (assProj.{u}).app (op ⦋1⦌) (ULift.up
      (ComposableArrows.mk₁ (X₀ := (m : Assoc)) (X₁ := (n : Assoc)) f)) =
        finStarEdge f.toFinPointed :=
    congrArg ULift.up (NerveOperads.nerveMap_mk₁ Ass.toFinPointed _)
  refine ⟨?_, fun x g hg hx => ?_, fun n x e hx he => ?_, fun n c hc => ?_⟩
  · exact UniverseLift.innerFibrations_map (Iso.refl _)
      (InfinityCat.innerFibration_nerveMap Ass.toFinPointed).mem
  · obtain ⟨x⟩ := x
    obtain ⟨m, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPointed.of m :=
      congrArg (fun s : finPointedNerve.{u} _⦋0⦌ => s.down.obj 0) hx
    obtain ⟨f, rfl⟩ := (existsUnique_lift_of_inert (n := b) φ hg).exists
    exact ⟨_, congrArg ULift.up (NerveOperads.δ_one_mk₁ _), hval f, isCocartesianEdge_assProj hg⟩
  · obtain ⟨x⟩ := x
    obtain ⟨m, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : m = n := congrArg (fun s : finPointedNerve.{u} _⦋0⦌ => s.down.obj 0) hx
    have hf (i) : ∃ f : Ass.Hom m 1, f.toFinPointed = FinPointed.proj m i ∧
        e i = ULift.up (ComposableArrows.mk₁ (X₀ := (m : Assoc)) (X₁ := (1 : ℕ)) f) := by
      obtain ⟨h₁, h₂, -⟩ := he i
      generalize e i = d at h₁ h₂ ⊢
      obtain ⟨d⟩ := d
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective d
      obtain rfl : a = (m : Assoc) :=
        congrArg (fun s : assNerve.{u} _⦋0⦌ => s.down.obj 0) h₁
      obtain rfl : b = (1 : ℕ) :=
        congrArg (fun s : finPointedNerve.{u} _⦋1⦌ => s.down.obj 1) h₂
      exact ⟨f, NerveOperads.mk₁_injective (congrArg ULift.down ((hval f).symm.trans h₂)), rfl⟩
    choose f hf hef using hf
    obtain rfl : e = _ := funext hef
    exact UniverseLift.isDiscreteRelativeLimit (Iso.refl _)
      (NerveOperads.isDiscreteRelativeLimit_nerveMap Ass.toFinPointed _
        (existsUnique_of_proj f hf))
  · refine ⟨ULift.up (ComposableArrows.mk₀ (n : Assoc)), ?_⟩
    choose f hf using fun i =>
      (existsUnique_lift_of_inert (FinPointed.proj n i) (FinPointed.inert_proj n i)).exists
    refine ⟨fun i => ULift.up (ComposableArrows.mk₁ (X₀ := (n : Assoc)) (X₁ := (1 : ℕ)) (f i)),
      congrArg ULift.up (ComposableArrows.ext₀ rfl), fun i =>
        ⟨congrArg ULift.up (NerveOperads.δ_one_mk₁ _), ?_, (hval (f i)).trans (by rw [hf i]),
          isCocartesianEdge_assProj (by
            rw [hval, hf i]
            exact FinPointed.inert_proj n i)⟩⟩
    have h := hc i
    generalize c i = d at h
    obtain ⟨d⟩ := d
    obtain ⟨d, rfl⟩ := ComposableArrows.mk₀_surjective d
    obtain rfl : d = (1 : ℕ) := congrArg (fun s : finPointedNerve.{u} _⦋0⦌ => s.down.obj 0) h
    exact congrArg ULift.up (NerveOperads.δ_zero_mk₁ _)

/-- The map with ordered fibres over an inert map. -/
noncomputable def liftOfInert {a b : FinPointed} {α : a ⟶ b} (hα : FinPointed.inert α) :
    Ass.Hom a b :=
  (existsUnique_lift_of_inert (m := a) (n := b) α hα).choose

/-- It is a lift. -/
theorem liftOfInert_toFinPointed {a b : FinPointed} {α : a ⟶ b} (hα : FinPointed.inert α) :
    (liftOfInert hα).toFinPointed = α :=
  (existsUnique_lift_of_inert (m := a) (n := b) α hα).choose_spec.1

/-- It is the only lift. -/
theorem eq_liftOfInert {a b : FinPointed} {α : a ⟶ b} (hα : FinPointed.inert α)
    {f : Ass.Hom a b} (hf : f.toFinPointed = α) : liftOfInert hα = f :=
  ((existsUnique_lift_of_inert (m := a) (n := b) α hα).choose_spec.2 f hf).symm

/-- Inert maps as maps with ordered fibres. -/
noncomputable def inertToAss :
    (arrowsSubcomplex.{u} FinPointed.inert : SSet.{u}) ⟶ assNerve.{u} where
  app d := ↾fun s => ULift.up
    { obj i := (s.1.down.obj i : Assoc)
      map f := liftOfInert (s.2 _ _ (leOfHom f))
      map_id i := eq_liftOfInert _ (s.1.down.map_id i).symm
      map_comp f g := eq_liftOfInert _ (by
        refine Eq.trans ?_ (s.1.down.map_comp f g).symm
        exact congrArg₂ (· ≫ ·) (liftOfInert_toFinPointed _) (liftOfInert_toFinPointed _)) }

/-- The map lies over pointed finite sets. -/
theorem inertToAss_assProj :
    inertToAss.{u} ≫ assProj = (arrowsSubcomplex.{u} FinPointed.inert).ι := by
  ext d s
  exact congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
    (liftOfInert_toFinPointed _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The image of an inert map is inert. -/
theorem isInertOver_inertToAss (e : (arrowsSubcomplex.{u} FinPointed.inert : SSet.{u}) _⦋1⦌) :
    IsInertOver assProj (inertToAss.app _ e) := by
  have h : FinPointed.inert (assProj.app _ (inertToAss.app _ e)).down.hom := by
    rw [show assProj.app _ (inertToAss.app _ e) = e.1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app inertToAss_assProj _) e]
    exact e.2 0 1 (Fin.zero_le _)
  exact ⟨h, isCocartesianEdge_assProj h⟩

end ComplementaryLemmas.LittleCubesTower
