/-
A functor on surfaces with values in sets that is not constant and is a left Kan extension of
its restriction to disks.
-/
import Canon.FactorizationHomology.Models.SurfaceSets
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNerveKanTypes

/-!
# The functor "a plane embeds", with values in sets

The functor with values in sets of the property "a plane embeds" sends a surface `M` to a set
with the one point `false` and, when there is a morphism from the plane to `M`, the second
point `true`.  It is not constant: its value at the empty surface has one point and its value
at the plane has two.  It is a left Kan extension of its restriction to disks, with values in
the sets under disjoint union, a target that is not a poset: the set `L M` is the colimit of
the sets `L N` over the morphisms `N ⟶ M` from the disjoint unions `N` of model disks.  The
point `false` comes from the empty disk, and the point `true` from every plane in `M`; two
planes in `M` give the same point of the colimit because, after they are shrunk, they are the
two members of a disjoint union of two planes in `M`.

## Main definitions and results

* `FactorizationHomology.Surface.setFunctor P hP`: the functor from surfaces to types of a
  property inherited along morphisms.
* `FactorizationHomology.Mfld2Op.setOfInvariant_app_edge`: the functor with values in sets of
  the property is this functor on the morphisms of surfaces.
* `FactorizationHomology.isLeftKanExtendedFromDisk2_setOfInvariant_hom_plane`: the functor of
  the property "a plane embeds" is a left Kan extension of its restriction to disks.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable {s : Bool}

section Functor

variable (P : Surface.{0} s → Prop) (hP : ∀ ⦃M N : Surface.{0} s⦄, (M ⟶ N) → P M → P N)

open Classical in
/-- The functor from surfaces to types of a property `P` of surfaces that is inherited along
morphisms: it sends a surface `M` to the set of the booleans `x` with `x = true → P M` and a
morphism to the inclusion. -/
noncomputable def Surface.setFunctor : Surface.{0} s ⥤ Type where
  obj M := {x : Bool // x = true → P M}
  map {_ N} _ := TypeCat.ofHom fun x =>
    ⟨x.1 && decide (P N), fun h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).2⟩
  map_id M := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    obtain ⟨x, hx⟩ := x
    cases x
    · rfl
    · exact decide_eq_true (hx rfl)
  map_comp {M N Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    obtain ⟨x, hx⟩ := x
    cases x
    · rfl
    · change decide (P Z) = (decide (P N) && decide (P Z))
      rw [decide_eq_true (hP f (hx rfl)), Bool.true_and]

/-- The functor of a property keeps the boolean `false`. -/
theorem Surface.setFunctor_map_false {M N : Surface.{0} s} (f : M ⟶ N)
    (c : (Surface.setFunctor P hP).obj M) (hc : c.1 = false) :
    ((Surface.setFunctor P hP).map f c).1 = false := by
  change (c.1 && _) = false
  rw [hc, Bool.false_and]

open Classical in
/-- The functor of a property keeps the boolean `true`. -/
theorem Surface.setFunctor_map_true {M N : Surface.{0} s} (f : M ⟶ N)
    (c : (Surface.setFunctor P hP).obj M) (hc : c.1 = true) :
    ((Surface.setFunctor P hP).map f c).1 = true := by
  change (c.1 && _) = true
  rw [hc, Bool.true_and]
  exact decide_eq_true (hP f (c.2 hc))

/-- The functor with values in sets of a property is, on the edge of a morphism of surfaces,
the functor of the property from surfaces to types. -/
theorem Mfld2Op.setOfInvariant_app_edge {N N' : Surface.{0} s} (g : N ⟶ N') :
    (Mfld2Op.setOfInvariant P hP).app _
        ((OperadicNerve.ofNerveUnderlying (U := Surface.forget.{0} s)
          (hC := Surface.continuous_comp.{0} s) fun _ _ f => Surface.Hom.injective f).app
            (op ⦋1⦌) (ComposableArrows.mk₁ g)).1 =
      (underlying TypeFam.proj).ι.app _ (TypeFam.underlyingIso.hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Surface.setFunctor P hP).map g))) := by
  have h1 := OperadicNerve.ofNerveUnderlying_app_mk₁ (U := Surface.forget.{0} s)
    (hC := Surface.continuous_comp.{0} s) (fun _ _ f => Surface.Hom.injective f) g
  refine (congrArg (fun z => (nerveMap PropFam.toTypeFam).app _
    ((Mfld2Op.ofInvariant P hP).app _ z)) h1).trans ?_
  refine (congrArg ((nerveMap PropFam.toTypeFam).app _)
    (Mfld2Op.ofInvariant_app_edge P hP _)).trans ?_
  refine (nerveMap_app_mk₁ _ _).trans ?_
  refine Eq.trans ?_ (nerveMap_app_mk₁ TypeFam.single ((Surface.setFunctor P hP).map g)).symm
  rfl

end Functor

/-- The functor with values in sets of the property "a plane embeds" is a left Kan extension
of its restriction to disks.  It is not constant: its value at the empty surface has one
point and its value at the plane has two points. -/
theorem isLeftKanExtendedFromDisk2_setOfInvariant_hom_plane (s b : Bool) :
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeFam.proj
      (Mfld2Op.setOfInvariant (fun M : Surface.{0} s => Nonempty (Surface.plane.{0} s ⟶ M))
        fun _ _ f h => h.map (· ≫ f)) := by
  intro M _
  let P : Surface.{0} s → Prop := fun M => Nonempty (Surface.plane.{0} s ⟶ M)
  have hP : ∀ ⦃M N : Surface.{0} s⦄, (M ⟶ N) → P M → P N := fun _ _ f h => h.map (· ≫ f)
  let L : Surface.{0} s ⥤ Type := Surface.setFunctor P hP
  have hinj : ∀ ⦃X Y : Surface.{0} s⦄ (f : X ⟶ Y),
      Function.Injective ((Surface.forget.{0} s).map f) := fun _ _ f => Surface.Hom.injective f
  have hmem : ∀ N : Surface.{0} s, N.IsDiskUnion b →
      Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) := fun N hN =>
    (vertex_mem_fullSubcomplex_iff _).2 fun _ => hN
  have hdisk : ∀ N : Surface.{0} s, Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) →
      N.IsDiskUnion b := fun N hN => (vertex_mem_fullSubcomplex_iff _).1 hN (0 : Fin 1)
  refine OperadicNerve.isLeftKanExtendedAt_of_existsUnique_desc hinj TypeFam.proj
    TypeFam.underlyingIso (Mfld2Op.setOfInvariant P hP) (Mfld2Op.setOfInvariant_comp_proj P hP)
    L (Disk2Op.{0} s b)
    (fun x h₁ h₀ => edge_mem_fullSubcomplex x ((vertex_mem_fullSubcomplex_iff _).1 h₁)
      ((vertex_mem_fullSubcomplex_iff _).1 h₀))
    (Mfld2Op.vertex M) rfl
    ((Mfld2Op.setOfInvariant_app_pt P hP M).trans
      (congrArg (fun φ : nerve Type ⟶ nerve TypeFam =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (L.obj M))) TypeFam.underlyingIso_hom_ι.symm))
    (fun g => Mfld2Op.setOfInvariant_app_edge P hP g) ?_
  intro β γ hγ
  -- the empty disk and the plane
  let E : Surface.{0} s := M.restrict ⊥
  have hE : Mfld2Op.pt E ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) :=
    hmem E (Surface.IsDiskUnion.of_isEmpty b _)
  obtain ⟨uE⟩ := Surface.nonempty_unique_hom_of_isEmpty E M
  let e₀ : E ⟶ M := uE.default
  let c₀ : L.obj E := ⟨false, fun h => absurd h (by decide)⟩
  have hpl : Mfld2Op.pt (Surface.plane.{0} s) ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) :=
    hmem _ (Surface.IsDiskUnion.of_mem_models (by cases b <;> decide))
  let t : L.obj (Surface.plane.{0} s) := ⟨true, fun _ => ⟨𝟙 _⟩⟩
  -- the value at `false`
  have hfalse : ∀ (N : Surface.{0} s) (hN : Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌))
      (g : N ⟶ M) (c : L.obj N), c.1 = false → γ N hN g c = γ E hE e₀ c₀ := by
    intro N hN g c hc
    obtain ⟨uN⟩ := Surface.nonempty_unique_hom_of_isEmpty E N
    have h1 := hγ E N uN.default g hE hN c₀
    have h2 : uN.default ≫ g = e₀ := uE.uniq _
    have h3 : L.map uN.default c₀ = c :=
      Subtype.ext ((Surface.setFunctor_map_false P hP _ c₀ rfl).trans hc.symm)
    rw [h2, h3] at h1
    exact h1.symm
  -- two planes in `M` give the same value at `true`
  have hplane : ∀ φ₁ φ₂ : Surface.plane.{0} s ⟶ M, γ _ hpl φ₁ t = γ _ hpl φ₂ t := by
    intro φ₁ φ₂
    obtain ⟨j₁, j₂, hd⟩ := Surface.exists_hom_plane_disjoint φ₁ φ₂
    obtain ⟨S, inl, inr, hS, -, -, -, -, hdesc⟩ := Surface.exists_sum_of_isDiskUnion
      (Surface.plane.{0} s) (Surface.plane.{0} s)
      (Surface.IsDiskUnion.of_mem_models (b := b) (by cases b <;> decide))
      (Surface.IsDiskUnion.of_mem_models (b := b) (by cases b <;> decide))
    obtain ⟨h, hl, hr⟩ := hdesc M (j₁ ≫ φ₁) (j₂ ≫ φ₂) (hinj _) (hinj _) hd
    have hS' := hmem S hS
    have ht : ∀ j : Surface.plane.{0} s ⟶ Surface.plane.{0} s, L.map j t = t := fun j =>
      Subtype.ext (Surface.setFunctor_map_true P hP j t rfl)
    have e1 : γ _ hpl φ₁ t = γ S hS' h (L.map inl t) := by
      have a1 := hγ _ _ j₁ φ₁ hpl hpl t
      have a2 := hγ _ _ inl h hpl hS' t
      rw [ht] at a1
      rw [hl] at a2
      exact a1.symm.trans a2
    have e2 : γ _ hpl φ₂ t = γ S hS' h (L.map inr t) := by
      have a1 := hγ _ _ j₂ φ₂ hpl hpl t
      have a2 := hγ _ _ inr h hpl hS' t
      rw [ht] at a1
      rw [hr] at a2
      exact a1.symm.trans a2
    have e3 : L.map inl t = L.map inr t :=
      Subtype.ext ((Surface.setFunctor_map_true P hP inl t rfl).trans
        (Surface.setFunctor_map_true P hP inr t rfl).symm)
    rw [e1, e2, e3]
  -- the value at `true`
  have htrue : ∀ (N : Surface.{0} s) (hN : Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌))
      (g : N ⟶ M) (c : L.obj N) (hc : c.1 = true) (φ : Surface.plane.{0} s ⟶ M),
      γ N hN g c = γ _ hpl φ t := by
    intro N hN g c hc φ
    obtain ⟨ψ⟩ := c.2 hc
    have h1 := hγ _ N ψ g hpl hN t
    have h3 : L.map ψ t = c :=
      Subtype.ext ((Surface.setFunctor_map_true P hP ψ t rfl).trans hc.symm)
    rw [h3] at h1
    exact h1.symm.trans (hplane _ _)
  refine ⟨fun x => if hx : x.1 = true then γ _ hpl (x.2 hx).some t else γ E hE e₀ c₀,
    fun N hN g c => ?_, fun f' hf' => funext fun x => ?_⟩
  · by_cases hc : c.1 = true
    · have hx : (L.map g c).1 = true := Surface.setFunctor_map_true P hP g c hc
      change (if hx : (L.map g c).1 = true then _ else _) = _
      rw [dif_pos hx]
      exact (htrue N hN g c hc _).symm
    · have hc' : c.1 = false := by simpa using hc
      have hx : ¬ (L.map g c).1 = true := by
        rw [Surface.setFunctor_map_false P hP g c hc']
        decide
      change (if hx : (L.map g c).1 = true then _ else _) = _
      rw [dif_neg hx]
      exact (hfalse N hN g c hc').symm
  · by_cases hx : x.1 = true
    · have h1 : L.map (x.2 hx).some t = x :=
        Subtype.ext ((Surface.setFunctor_map_true P hP _ t rfl).trans hx.symm)
      change f' x = (if hx : x.1 = true then _ else _)
      rw [dif_pos hx, ← hf' _ hpl (x.2 hx).some t, h1]
    · have hx' : x.1 = false := by simpa using hx
      have h1 : L.map e₀ c₀ = x :=
        Subtype.ext ((Surface.setFunctor_map_false P hP e₀ c₀ rfl).trans hx'.symm)
      change f' x = (if hx : x.1 = true then _ else _)
      rw [dif_neg hx, ← hf' E hE e₀ c₀, h1]

end FactorizationHomology
