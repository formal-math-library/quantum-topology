import Canon.Lemmas.CategoryTheory.Triangulated.ExactCoefficients

/-!
# Upper bounds of maps and of functors

The objects whose maps to the values of several functors are bounded above, with one bound for all
these functors, form a thick subcategory.  A functor between categories with t-structures whose
values at coconnected objects are bounded above has one bound for all of them, since a coproduct of
coconnected objects is coconnected.

## Main definition and results

* `CategoryTheory.Triangulated.mapsBoundedAbove`: objects with maps bounded above.
* `CategoryTheory.Triangulated.TStructure.exists_forall_le`: one bound for a functor.
-/

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace CategoryTheory.Triangulated

section Maps

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasShift C ℤ]

namespace NoMaps

variable {y M : C} {n : ℤ}

theorem of_retract {x : C} (r : Retract x y) (h : NoMaps y M n) : NoMaps x M n := fun f => by
  rw [← Category.id_comp f, ← r.retract, Category.assoc, h (r.r ≫ f), comp_zero]

/-- Maps to the values of a right adjoint. -/
theorem of_adjunction [Preadditive D] [HasShift D ℤ] {e : D ⥤ C} {R : C ⥤ D} (adj : e ⊣ R)
    [R.CommShift ℤ] [R.PreservesZeroMorphisms] {K : D} (h : NoMaps (e.obj K) M n) :
    NoMaps K (R.obj M) n := fun f => by
  have h' := h ((adj.homEquiv _ _).symm (f ≫ (R.commShiftIso n).inv.app M))
  rwa [Equiv.symm_apply_eq, adj.homEquiv_unit, R.map_zero, comp_zero,
    Preadditive.IsIso.comp_right_eq_zero] at h'

/-- Maps from the values of a left adjoint. -/
theorem obj_of_adjunction [Preadditive D] [HasShift D ℤ] {e : D ⥤ C} {R : C ⥤ D} (adj : e ⊣ R)
    [e.CommShift ℤ] {K : D} (h : NoMaps K (R.obj M) n) : NoMaps (e.obj K) M n := fun f => by
  let := adj.rightAdjointCommShift ℤ
  exact (adj.homEquiv _ _).injective ((cancel_mono ((R.commShiftIso n).hom.app M)).1
    ((h _).trans (h _).symm))

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Maps from a shift. -/
theorem of_shift {a m : ℤ} (h : NoMaps y M m) (hn : m + a = n) : NoMaps (y⟦a⟧) M n := fun f => by
  obtain ⟨g, hg⟩ := (shiftFunctor C a).map_surjective (f ≫ (shiftFunctorAdd' C m a n hn).hom.app M)
  rw [h g, Functor.map_zero] at hg
  rw [← cancel_mono ((shiftFunctorAdd' C m a n hn).hom.app M), ← hg, zero_comp]

theorem eq_zero (h : NoMaps y M n) (f : y⟦-n⟧ ⟶ M) : f = 0 :=
  (shiftFunctor C n).map_injective (((cancel_epi (shiftNegShift y n).inv).1
    ((h _).trans comp_zero.symm)).trans ((shiftFunctor C n).map_zero _ _).symm)

end NoMaps

variable {ι : Type*} (V : ι → D ⥤ C) (J : Set ι) (B : ObjectProperty D)

/-- The objects whose maps to the values of the functors `V i`, for `i` in `J`, at each object of
`B` are bounded above, with one bound for all these functors. -/
def mapsBoundedAbove : ObjectProperty C :=
  fun T => ∀ F, B F → ∃ n : ℤ, ∀ i ∈ J, ∀ m > n, NoMaps T ((V i).obj F) m

instance : (mapsBoundedAbove V J B).IsStableUnderRetracts where
  of_retract r h F hF := by
    obtain ⟨n, hn⟩ := h F hF
    exact ⟨n, fun i hi m hm => (hn i hi m hm).of_retract r⟩

instance [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    (mapsBoundedAbove V J B).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun _ _ => ⟨0, fun _ _ _ _ _ => (isZero_zero C).eq_of_src _ _⟩⟩
  isStableUnderShiftBy a := ⟨fun T h F hF => by
    obtain ⟨n, hn⟩ := h F hF
    exact ⟨n + a, fun i hi m hm => (hn i hi (m - a) (by lia)).of_shift (by lia)⟩⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun F hF => by
    obtain ⟨a, ha⟩ := h₁ F hF
    obtain ⟨b, hb⟩ := h₃ F hF
    refine ⟨max a b, fun i hi m hm f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f (ha i hi m (by lia) _)
    rw [hb i hi m (by lia) g, comp_zero]

end Maps

/-- **One bound for all values**: a functor whose values at coconnected objects are bounded above
has one bound for all these values. -/
theorem TStructure.exists_forall_le {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [IsTriangulated D]
    [HasCoproductsOfShape ℕ C] {s : TStructure C} {t : TStructure D} {G : C ⥤ D}
    (h : ∀ F, s.le 0 F → ∃ n, t.le n (G.obj F)) : ∃ n, ∀ F, s.le 0 F → t.le n (G.obj F) := by
  by_contra! hn
  choose F hF hF' using fun n : ℕ => hn n
  have h₁ : s.le 0 (∐ F) := by
    refine ((s.isLE_iff_orthogonal 0 1 rfl _).2 fun Y f hY => Sigma.hom_ext _ _ fun n => ?_).le
    have : s.IsLE (F n) 0 := ⟨hF n⟩
    rw [comp_zero]
    exact s.zero (Sigma.ι F n ≫ f) 0 1 (by lia)
  obtain ⟨n, hn⟩ := h _ h₁
  have h₂ : t.IsLE (G.obj (∐ F)) n := ⟨hn⟩
  refine hF' n.toNat ((t.isLE_iff_orthogonal _ (n.toNat + 1) rfl _).2 fun Y f hY => ?_).le
  have : t.IsGE Y (n + 1) := t.isGE_of_ge Y (n + 1) (n.toNat + 1) (by lia)
  let q : ∐ F ⟶ F n.toNat := Sigma.desc (Pi.single (M := fun i => F i ⟶ F n.toNat) n.toNat (𝟙 _))
  have hq : Sigma.ι F n.toNat ≫ q = 𝟙 _ := by simp [q]
  rw [← Category.id_comp f, ← G.map_id, ← hq, G.map_comp, Category.assoc,
    t.zero (G.map q ≫ f) n (n + 1) (by lia), comp_zero]

end CategoryTheory.Triangulated
