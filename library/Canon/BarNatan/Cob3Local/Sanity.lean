import Canon.BarNatan.Cob3Local
import Canon.BarNatan.SphereRelation
import Canon.BarNatan.TorusRelation
import Canon.BarNatan.FourTubeRelation
import Canon.BarNatan.Cob3.Sanity

/-!
# Tests for the category `Cob³/l`

`Cob3Local k` is `Cob3l k`, and the functor `Cob3Local.proj k` is its quotient functor.  The
objects are the smoothings, and every morphism is the class of a formal combination of
cobordisms.  Two formal combinations have the same class exactly when they are related by the
local relations; in particular when they are related by `S`, by `T` or by `4Tu`, and the
classes of sums are the sums of the classes.  The category is the universal one with these
properties: an additive functor on the pre-additive category of cobordisms that does not tell
apart combinations related by `S`, by `T` or by `4Tu` factors through `Cob3Local.proj k` in
exactly one way.  The relations do not collapse the category: no nonzero multiple of the
identity of the empty smoothing has the class of zero, and neither has the torus, which is `n`
times that identity for `n = 2` alone.  Consequences of the relations are computed: neck
cutting, and the vanishing of twice the closed surface of genus two.  The
pre-additive category of cobordisms itself is not `Cob³/l`: the sphere is not zero there, so the
functor `Cob3Local.proj 0` is not faithful and the identity functor does not factor through it.
-/

namespace BarNatan

namespace Cob3LocalSanity

open CategoryTheory Cob3Sanity

variable {k : ℕ} {O O' : Smoothing k}

/-- `Cob³/l(B)` is the category `Cob3l k`. -/
theorem cob3Local_eq : Cob3Local k = Cat.of (Cob3l k) :=
  rfl

/-- The functor to `Cob³/l(B)` is the quotient functor onto `Cob3l k`. -/
theorem proj_eq : Cob3Local.proj k = Cob3l.quotient k :=
  rfl

/-- The objects of `Cob³/l(B)` coincide with the objects of `Cob³(B)`, the smoothings. -/
theorem proj_obj_bijective :
    Function.Bijective fun O : Smoothing k => (Cob3Local.proj k).obj (Cob3.freeOf O) :=
  ⟨fun _ _ h => congrArg Cob3l.smoothing h, fun X => ⟨Cob3l.smoothing X, rfl⟩⟩

/-- The morphisms of `Cob³/l(B)` come from `Cob³(B)`: each is the class of a formal combination
of cobordisms. -/
theorem proj_map_surjective
    (f : (Cob3Local.proj k).obj (Cob3.freeOf O) ⟶ (Cob3Local.proj k).obj (Cob3.freeOf O')) :
    ∃ c : Cob3.freeOf O ⟶ Cob3.freeOf O', (Cob3Local.proj k).map c = f :=
  (CategoryTheory.Quotient.functor (localRel k)).map_surjective f

/-- Two formal combinations of cobordisms have the same class exactly when they are related by
the local relations. -/
theorem proj_map_eq_iff (f g : Cob3.freeOf O ⟶ Cob3.freeOf O') :
    (Cob3Local.proj k).map f = (Cob3Local.proj k).map g ↔ localRel k f g :=
  CategoryTheory.Quotient.functor_map_eq_iff (localRel k) f g

/-- The relation `S` holds in `Cob³/l(B)`: a cobordism with a closed sphere is zero. -/
theorem proj_map_sphere (C : Cobordism O O') (h : 0 ∈ C.closed) :
    (Cob3Local.proj k).map (Cob3.freeMk C) = (Cob3Local.proj k).map 0 :=
  (proj_map_eq_iff _ _).2 (AddSubgroup.subset_closure
    ⟨O, O', 𝟙 _, Cob3.freeMk C, 𝟙 _, Or.inl ⟨C, h, rfl⟩, by
      rw [sub_zero, Category.comp_id, Category.id_comp]⟩)

/-- The relation `T` holds in `Cob³/l(B)`: a cobordism with one more closed torus is twice the
cobordism. -/
theorem proj_map_torus (C : Cobordism O O') :
    (Cob3Local.proj k).map (Cob3.freeMk (C.addClosed 1)) =
      (Cob3Local.proj k).map (2 • Cob3.freeMk C) :=
  (proj_map_eq_iff _ _).2 (AddSubgroup.subset_closure
    ⟨O, O', 𝟙 _, _, 𝟙 _, Or.inr (Or.inl ⟨C, rfl⟩), by
      rw [Category.comp_id, Category.id_comp, two_nsmul]⟩)

/-- The local relations contain the relations `S`, `T` and `4Tu`. -/
theorem localRel_of_rel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g) : localRel k f g := by
  rcases h with h | h | h
  · refine AddSubgroup.closure_mono ?_ h
    rintro x ⟨C, hC, rfl⟩
    exact ⟨O, O', 𝟙 _, Cob3.freeMk C, 𝟙 _, Or.inl ⟨C, hC, rfl⟩, by
      rw [Category.comp_id, Category.id_comp]⟩
  · refine AddSubgroup.closure_mono ?_ h
    rintro x ⟨C, rfl⟩
    exact ⟨O, O', 𝟙 _, _, 𝟙 _, Or.inr (Or.inl ⟨C, rfl⟩), by
      rw [Category.comp_id, Category.id_comp]⟩
  · refine AddSubgroup.closure_mono ?_ h
    rintro x ⟨D, rfl⟩
    have hD : Cob3.freeMk ((Cobordism.tube O 0 1).comp D) +
        Cob3.freeMk ((Cobordism.tube O 2 3).comp D) -
        (Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
          Cob3.freeMk ((Cobordism.tube O 1 3).comp D)) ∈ localGen O O' := by
      refine Or.inr (Or.inr ⟨D, ?_⟩)
      have h : (fourTuTerms.map fun t =>
          t.1 • Cob3.freeMk ((Cobordism.tube O t.2.1 t.2.2).comp D)).sum =
          (1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 0 1).comp D) +
            ((1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 2 3).comp D) +
              ((-1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
                ((-1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 1 3).comp D) + 0))) := rfl
      rw [h, one_smul, one_smul, neg_smul, neg_smul, one_smul, one_smul, add_zero]
      abel
    exact ⟨O, O', 𝟙 _, _, 𝟙 _, hD, by rw [Category.comp_id, Category.id_comp]⟩

/-- Formal combinations of cobordisms related by `S`, by `T` or by `4Tu` have the same class in
`Cob³/l(B)`. -/
theorem proj_map_eq_of_rel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g) :
    (Cob3Local.proj k).map f = (Cob3Local.proj k).map g :=
  (proj_map_eq_iff f g).2 (localRel_of_rel h)

/-- The relation `4Tu` holds in `Cob³/l(B)`. -/
theorem proj_map_fourTube (D : Cobordism (O.addLoops 4) O') :
    (Cob3Local.proj k).map (Cob3.freeMk ((Cobordism.tube O 0 1).comp D) +
        Cob3.freeMk ((Cobordism.tube O 2 3).comp D)) =
      (Cob3Local.proj k).map (Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
        Cob3.freeMk ((Cobordism.tube O 1 3).comp D)) :=
  proj_map_eq_of_rel (Or.inr (Or.inr (AddSubgroup.subset_closure ⟨D, rfl⟩)))

/-- The classes of formal combinations add up: the sum of two classes is the class of the sum,
whatever combinations are taken in the classes. -/
theorem proj_map_add {f₁ f₂ g₁ g₂ : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (hf : (Cob3Local.proj k).map f₁ = (Cob3Local.proj k).map f₂)
    (hg : (Cob3Local.proj k).map g₁ = (Cob3Local.proj k).map g₂) :
    (Cob3Local.proj k).map (f₁ + g₁) = (Cob3Local.proj k).map (f₂ + g₂) :=
  (proj_map_eq_iff _ _).2
    (localRel_add f₁ f₂ g₁ g₂ ((proj_map_eq_iff _ _).1 hf) ((proj_map_eq_iff _ _).1 hg))

/-- An additive functor that does not tell apart formal combinations related by `S`, by `T` or by
`4Tu` kills the combinations listed in `localGen`. -/
theorem map_eq_zero_of_mem_localGen {D : Type*} [Category D] [Preadditive D]
    (F : Free ℤ (Cob3 k) ⥤ D) [F.Additive]
    (hF : ∀ {O O' : Smoothing k} (f g : Cob3.freeOf O ⟶ Cob3.freeOf O'),
      sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g → F.map f = F.map g)
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') : F.map x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨E, rfl⟩
  · have h0 : sphereRel (Cob3.freeMk C) 0 := by
      unfold sphereRel
      rw [sub_zero]
      exact AddSubgroup.subset_closure ⟨C, hC, rfl⟩
    rw [hF _ _ (Or.inl h0), F.map_zero]
  · have h0 : torusRel (Cob3.freeMk (C.addClosed 1)) (Cob3.freeMk C + Cob3.freeMk C) :=
      AddSubgroup.subset_closure ⟨C, rfl⟩
    rw [F.map_sub, hF _ _ (Or.inr (Or.inl h0)), sub_self]
  · have h0 : fourTubeRel
        (Cob3.freeMk ((Cobordism.tube O 0 1).comp E) +
          Cob3.freeMk ((Cobordism.tube O 2 3).comp E))
        (Cob3.freeMk ((Cobordism.tube O 0 2).comp E) +
          Cob3.freeMk ((Cobordism.tube O 1 3).comp E)) :=
      AddSubgroup.subset_closure ⟨E, rfl⟩
    have h1 := hF _ _ (Or.inr (Or.inr h0))
    have h2 : (fourTuTerms.map fun t =>
        t.1 • Cob3.freeMk ((Cobordism.tube O t.2.1 t.2.2).comp E)).sum =
        Cob3.freeMk ((Cobordism.tube O 0 1).comp E) +
          Cob3.freeMk ((Cobordism.tube O 2 3).comp E) -
          (Cob3.freeMk ((Cobordism.tube O 0 2).comp E) +
            Cob3.freeMk ((Cobordism.tube O 1 3).comp E)) := by
      have h3 : (fourTuTerms.map fun t =>
          t.1 • Cob3.freeMk ((Cobordism.tube O t.2.1 t.2.2).comp E)).sum =
          (1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 0 1).comp E) +
            ((1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 2 3).comp E) +
              ((-1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 0 2).comp E) +
                ((-1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 1 3).comp E) + 0))) := rfl
      rw [h3, one_smul, one_smul, neg_smul, neg_smul, one_smul, one_smul, add_zero]
      abel
    rw [h2, F.map_sub, h1, sub_self]

/-- An additive functor that does not tell apart formal combinations related by `S`, by `T` or by
`4Tu` does not tell apart formal combinations related by the local relations. -/
theorem map_eq_of_localRel {D : Type*} [Category D] [Preadditive D]
    (F : Free ℤ (Cob3 k) ⥤ D) [F.Additive]
    (hF : ∀ {O O' : Smoothing k} (f g : Cob3.freeOf O ⟶ Cob3.freeOf O'),
      sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g → F.map f = F.map g)
    (X Y : Free ℤ (Cob3 k)) (f g : X ⟶ Y) (h : localRel k f g) : F.map f = F.map g := by
  rw [← sub_eq_zero, ← F.map_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => F.map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    rw [F.map_comp, F.map_comp, map_eq_zero_of_mem_localGen F hF hx, Limits.zero_comp,
      Limits.comp_zero]
  · exact F.map_zero _ _
  · intro y z _ _ hy hz
    rw [F.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [F.map_neg, hy, neg_zero]

/-- `Cob³/l(B)` is the universal category in which the relations `S`, `T` and `4Tu` hold: an
additive functor on the pre-additive category of cobordisms that does not tell apart formal
combinations related by `S`, by `T` or by `4Tu` factors through `Cob3Local.proj k`, in exactly
one way. -/
theorem existsUnique_lift {D : Type*} [Category D] [Preadditive D]
    (F : Free ℤ (Cob3 k) ⥤ D) [F.Additive]
    (hF : ∀ {O O' : Smoothing k} (f g : Cob3.freeOf O ⟶ Cob3.freeOf O'),
      sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g → F.map f = F.map g) :
    ∃! G : Cob3Local k ⥤ D, Cob3Local.proj k ⋙ G = F :=
  ⟨CategoryTheory.Quotient.lift (localRel k) F (map_eq_of_localRel F hF),
    CategoryTheory.Quotient.lift_spec (localRel k) F (map_eq_of_localRel F hF),
    fun G hG => CategoryTheory.Quotient.lift_unique (localRel k) F (map_eq_of_localRel F hF) G hG⟩

/-- No nonzero multiple of the identity of the empty smoothing has the class of zero: the local
relations do not collapse the category. -/
theorem proj_map_zsmul_id_iff (n : ℤ) :
    (Cob3Local.proj 0).map (n • 𝟙 (Cob3.freeOf (loops 0))) = (Cob3Local.proj 0).map 0 ↔
      n = 0 := by
  rw [proj_eq, Functor.map_zsmul, Functor.map_zero, CategoryTheory.Functor.map_id]
  exact zsmul_id_eq_zero_iff n

/-- The closed torus does not have the class of zero. -/
theorem proj_map_torus_ne :
    (Cob3Local.proj 0).map (Cob3.freeMk (closedSurface 1)) ≠ (Cob3Local.proj 0).map 0 := by
  rw [proj_eq, Functor.map_zero]
  exact torus_ne_zero

/-- In `Cob³/l(∅)` the closed torus is `n` times the identity of the empty smoothing exactly
when `n = 2`. -/
theorem proj_map_torus_eq_zsmul_iff (n : ℤ) :
    (Cob3Local.proj 0).map (Cob3.freeMk (closedSurface 1)) =
      (Cob3Local.proj 0).map (n • 𝟙 (Cob3.freeOf (loops 0))) ↔ n = 2 := by
  rw [proj_eq, Functor.map_zsmul, CategoryTheory.Functor.map_id]
  have h : (Cob3l.quotient 0).map (Cob3.freeMk (closedSurface 1)) =
      (2 : ℤ) • 𝟙 (Cob3l.of (loops 0)) := torus_eq_two.trans (ofNat_zsmul _ 2).symm
  rw [h]
  refine ⟨fun h2 => ?_, fun h2 => by rw [h2]; rfl⟩
  have h3 : (2 - n) • 𝟙 (Cob3l.of (loops 0)) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h2
  exact (sub_eq_zero.1 ((zsmul_id_eq_zero_iff _).1 h3)).symm

/-- Neck cutting, a consequence of `4Tu`, holds in `Cob³/l(∅)`: twice a tube is the sum of the
two ways of cutting it into two disks and adding a handle to one of them. -/
theorem proj_map_neck_cutting :
    (Cob3Local.proj 0).map (2 • Cob3.freeMk (annulus 0)) =
      (Cob3Local.proj 0).map (Cob3.freeMk (twoDisks 1 0) + Cob3.freeMk (twoDisks 0 1)) := by
  rw [proj_eq, Functor.map_nsmul, Functor.map_add]
  exact neck_cutting

/-- Twice the closed surface of genus two is zero in `Cob³/l(∅)`, a consequence of the three
relations together: cut the neck between its two handles by `4Tu`, and trade the tori for
factors of two by `T`. -/
theorem proj_map_two_nsmul_genus_two :
    (Cob3Local.proj 0).map (2 • Cob3.freeMk (closedSurface 2)) = (Cob3Local.proj 0).map 0 := by
  rw [proj_eq, Functor.map_nsmul, Functor.map_zero]
  exact two_nsmul_genus_two

/-- The closed sphere, which is not zero as a formal combination of cobordisms, has the class of
zero: the functor to `Cob³/l(∅)` is not faithful. -/
theorem not_faithful_proj : ¬ (Cob3Local.proj 0).Faithful := fun h =>
  freeMk_ne_zero (closedSurface 0)
    (h.map_injective (proj_map_sphere (closedSurface 0) (by decide)))

/-- The pre-additive category of cobordisms is not `Cob³/l`: its identity functor does not
factor through the functor to `Cob³/l(∅)`. -/
theorem not_exists_comp_eq_id :
    ¬ ∃ G : Cob3Local 0 ⥤ Free ℤ (Cob3 0), Cob3Local.proj 0 ⋙ G = 𝟭 _ := by
  rintro ⟨G, hG⟩
  have h : (Cob3Local.proj 0 ⋙ G).Faithful := by
    rw [hG]
    infer_instance
  exact not_faithful_proj (Functor.Faithful.of_comp (Cob3Local.proj 0) G)

end Cob3LocalSanity

end BarNatan
