import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.NerveNotDiscrete

/-!
# Tests of weak homotopy equivalences of simplicial sets

The simplicial sets that the notion `HigherCat.IsWeakEquivalence` is tested against are the
fibrant ones. The notion is tested on homotopy equivalences (in particular on nerves of adjoint
functors), on the closure properties of the weak equivalences of a model structure
(two-out-of-three, retracts), on trivial fibrations (they are weak homotopy equivalences), on
finite products (the product of two weak homotopy equivalences is one), on anodyne extensions
(horn inclusions and their pushouts, among them one without any inverse up to homotopy), on the
inclusion of the empty simplicial set into a nonempty one, which is not one, on connected
components and discrete simplicial sets (there the weak homotopy equivalences are the bijections;
the map from the nerve of a non-trivial group to the point is one on components and is not one),
and on Kan complexes, where a weak homotopy equivalence has an inverse up to homotopy. The sets
of homotopy classes that the notion is stated with are Mathlib's sets of homotopy classes of
morphisms relative to the empty subcomplexes.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Limits

variable {X Y Z : SSet.{u}}

/-! ### Homotopy classes -/

/-- The set of homotopy classes of maps `K ⟶ W` is Mathlib's set of homotopy classes of
morphisms relative to the empty subcomplexes: a bijection matches the class of a map `f` with
the class of `f` regarded as a relative morphism. -/
theorem exists_homotopyClass_equiv_relativeMorphism (K W : SSet.{u}) :
    ∃ e : HomotopyClass K W ≃
        SSet.RelativeMorphism.HomotopyClass (⊥ : K.Subcomplex) (⊥ : W.Subcomplex)
          (SSet.Subcomplex.isInitialBot.to _),
      ∀ f : K ⟶ W,
        e (HomotopyClass.mk f) = (SSet.RelativeMorphism.botEquiv.symm f).homotopyClass :=
  ⟨Quot.congr SSet.RelativeMorphism.botEquiv.symm fun _ _ => Iff.rfl, fun _ => rfl⟩

/-! ### The test objects -/

open SSet.modelCategoryQuillen in
/-- The test objects are the fibrant simplicial sets: a map `f` is a weak homotopy equivalence
exactly when `f^* : [Y, W] → [X, W]` is bijective for every simplicial set `W` whose map to the
final simplicial set has the right lifting property with respect to all anodyne extensions. -/
theorem isWeakEquivalence_iff_forall_fibrant (f : X ⟶ Y) :
    IsWeakEquivalence f ↔ ∀ W : SSet.{u}, SSet.anodyneExtensions.rlp (terminal.from W) →
      Function.Bijective (HomotopyClass.precomp f W) := by
  have key (W : SSet.{u}) :
      SSet.anodyneExtensions.rlp (terminal.from W) ↔ SSet.KanComplex W := by
    rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, fibration_iff,
      SSet.anodyneExtensions_eq_llp_rlp, MorphismProperty.rlp_llp_rlp]
  exact ⟨fun h W hW => have := (key W).1 hW; h W, fun h W hW => h W ((key W).2 hW)⟩

/-! ### Homotopy equivalences -/

/-- A map with a two-sided inverse up to homotopy (in the generated equivalence relation) is a
weak homotopy equivalence. -/
theorem isWeakEquivalence_of_homotopyEquiv (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (𝟙 X))
    (hgf : HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 Y)) : IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_homotopyInverse f g hfg hgf W

/-- An isomorphism of simplicial sets is a weak homotopy equivalence. -/
theorem isWeakEquivalence_iso (e : X ≅ Y) : IsWeakEquivalence e.hom :=
  fun W _ => HomotopyClass.precomp_bijective_of_homotopyInverse e.hom e.inv
    (by rw [e.hom_inv_id]) (by rw [e.inv_hom_id]) W

/-- A functor with a right adjoint induces a weak homotopy equivalence between the nerves: the
unit and the counit give simplicial homotopies. For instance the nerve of a category with a
terminal object is weakly contractible. -/
theorem isWeakEquivalence_nerveMap_leftAdjoint {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : IsWeakEquivalence (nerveMap F) :=
  fun W _ => HomotopyClass.precomp_bijective_of_homotopyInverse (nerveMap F) (nerveMap G)
    (HomotopyClass.mk_eq_of_homotopy (nerveHomotopy adj.unit)).symm
    (HomotopyClass.mk_eq_of_homotopy (nerveHomotopy adj.counit)) W

/-- A map with the same homotopy class as a weak homotopy equivalence is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_of_homotopic {f f' : X ⟶ Y} (hf : IsWeakEquivalence f)
    (h : HomotopyClass.mk f = HomotopyClass.mk f') : IsWeakEquivalence f' := by
  intro W _
  rw [← HomotopyClass.precomp_eq_of_mk_eq h W]
  exact hf W

/-! ### Two-out-of-three and retracts -/

/-- Weak homotopy equivalences compose. -/
theorem isWeakEquivalence_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ≫ g) := by
  intro W _
  rw [HomotopyClass.precomp_comp]
  exact (hf W).comp (hg W)

/-- If `f` and `f ≫ g` are weak homotopy equivalences, so is `g`. -/
theorem isWeakEquivalence_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsWeakEquivalence f)
    (hfg : IsWeakEquivalence (f ≫ g)) : IsWeakEquivalence g := by
  intro W _
  have h := hfg W
  rw [HomotopyClass.precomp_comp] at h
  exact (Function.Bijective.of_comp_iff' (hf W) _).1 h

/-- If `g` and `f ≫ g` are weak homotopy equivalences, so is `f`. -/
theorem isWeakEquivalence_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsWeakEquivalence g)
    (hfg : IsWeakEquivalence (f ≫ g)) : IsWeakEquivalence f := by
  intro W _
  have h := hfg W
  rw [HomotopyClass.precomp_comp] at h
  exact (Function.Bijective.of_comp_iff _ (hg W)).1 h

/-- A retract of a weak homotopy equivalence is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_retract {X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : RetractArrow f f') (hf' : IsWeakEquivalence f') : IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_retractArrow h W (hf' W)

section Cartesian

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

/-! ### Trivial fibrations -/

/-- A trivial fibration, that is, a map with the right lifting property with respect to the
boundary inclusions `∂Δ[n] ⟶ Δ[n]` (equivalently, to all monomorphisms), is a weak homotopy
equivalence: it has a section, and the section is an inverse up to homotopy. -/
theorem isWeakEquivalence_of_rlp_boundary_ι {p : X ⟶ Y} (hp : SSet.modelCategoryQuillen.I.rlp p) :
    IsWeakEquivalence p := by
  rw [← SSet.rlp_monomorphisms] at hp
  -- a section, by lifting against the inclusion of the empty simplicial set
  have h₁ := hp (⊥ : Y.Subcomplex).ι (inferInstanceAs (Mono (⊥ : Y.Subcomplex).ι))
  obtain ⟨s, -, hs⟩ : ∃ s : Y ⟶ X, (⊥ : Y.Subcomplex).ι ≫ s = SSet.Subcomplex.isInitialBot.to X ∧
      s ≫ p = 𝟙 Y := by
    have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι p (𝟙 Y) :=
      ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  -- a homotopy from the identity to `p ≫ s`, by lifting against the inclusion of the two ends
  -- of the cylinder
  have hm : Mono ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ X) :=
    ⟨fun g h e => by
      apply CartesianMonoidalCategory.hom_ext
      · have e' := congrArg (· ≫ fst _ _) e
        simp only [Category.assoc, whiskerRight_fst] at e'
        exact (cancel_mono _).1 (by simpa only [Category.assoc] using e')
      · have e' := congrArg (· ≫ snd _ _) e
        simpa only [Category.assoc, whiskerRight_snd] using e'⟩
  have h₂ := hp _ hm
  have hd : boundaryOneTensorDesc (𝟙 X) (p ≫ s) ≫ p = boundaryOneTensorDesc p p := by
    ext n t
    change p.app n (if SSet.stdSimplex.asOrderHom t.1.1 0 = 0 then t.2
      else s.app n (p.app n t.2)) = if SSet.stdSimplex.asOrderHom t.1.1 0 = 0 then p.app n t.2
      else p.app n t.2
    have e := congrArg (fun φ : Y ⟶ Y => φ.app n (p.app n t.2)) hs
    split_ifs
    · rfl
    · exact e
  obtain ⟨L, hL, -⟩ : ∃ L : (Δ[1] : SSet.{u}) ⊗ X ⟶ X,
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ X ≫ L = boundaryOneTensorDesc (𝟙 X) (p ≫ s) ∧
        L ≫ p = snd _ _ ≫ p := by
    have sq : CommSq (boundaryOneTensorDesc (𝟙 X) (p ≫ s))
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ X) p (snd _ _ ≫ p) := by
      refine ⟨?_⟩
      rw [hd, boundary_ι_whiskerRight_comp]
      simp [pathSpace.incl]
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hL
  have i₀ : (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) ≫ (β_ X Δ[1]).hom = pathSpace.incl X 0 := by
    ext : 1 <;> simp [pathSpace.incl, SSet.ι₀]
  have i₁ : (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) ≫ (β_ X Δ[1]).hom = pathSpace.incl X 1 := by
    ext : 1 <;> simp [pathSpace.incl, SSet.ι₁]
  refine isWeakEquivalence_of_homotopyEquiv p s ?_ (by rw [hs])
  refine (HomotopyClass.mk_eq_of_homotopy
    { h := (β_ X Δ[1]).hom ≫ L
      h₀ := ((reassoc_of% i₀) L).trans e₀
      h₁ := ((reassoc_of% i₁) L).trans e₁
      rel := ?_ }).symm
  ext _ ⟨⟨_, hx⟩, _⟩
  simp at hx

/-! ### Finite products -/

/-- A homotopy between two maps `A ⊗ K ⟶ W` is the same thing as a homotopy between the adjoint
maps `K ⟶ W^A`. -/
theorem nonempty_homotopy_curry_iff {A K W : SSet.{u}} (φ ψ : A ⊗ K ⟶ W) :
    Nonempty (SSet.Homotopy φ ψ) ↔ Nonempty (SSet.Homotopy (curry φ) (curry ψ)) := by
  have i₀ : A ◁ (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (α_ A K Δ[1]).inv = SSet.ι₀ := by
    ext : 1
    · ext : 1 <;> simp [SSet.ι₀]
    · simp [SSet.ι₀]
  have i₁ : A ◁ (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (α_ A K Δ[1]).inv = SSet.ι₁ := by
    ext : 1
    · ext : 1 <;> simp [SSet.ι₁]
    · simp [SSet.ι₁]
  constructor
  · rintro ⟨H⟩
    have e₀ : SSet.ι₀ ≫ curry ((α_ A K Δ[1]).inv ≫ H.h) = curry φ := by
      rw [← curry_natural_left, reassoc_of% i₀, H.h₀]
    have e₁ : SSet.ι₁ ≫ curry ((α_ A K Δ[1]).inv ≫ H.h) = curry ψ := by
      rw [← curry_natural_left, reassoc_of% i₁, H.h₁]
    refine ⟨{ h := curry ((α_ A K Δ[1]).inv ≫ H.h), h₀ := e₀, h₁ := e₁, rel := ?_ }⟩
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rintro ⟨H⟩
    have e₀ : SSet.ι₀ ≫ (α_ A K Δ[1]).hom ≫ uncurry H.h = φ := by
      rw [← reassoc_of% i₀, Iso.inv_hom_id_assoc, ← uncurry_natural_left, H.h₀, uncurry_curry]
    have e₁ : SSet.ι₁ ≫ (α_ A K Δ[1]).hom ≫ uncurry H.h = ψ := by
      rw [← reassoc_of% i₁, Iso.inv_hom_id_assoc, ← uncurry_natural_left, H.h₁, uncurry_curry]
    refine ⟨{ h := (α_ A K Δ[1]).hom ≫ uncurry H.h, h₀ := e₀, h₁ := e₁, rel := ?_ }⟩
    ext _ ⟨⟨_, hx⟩, _⟩
    exact False.elim hx

/-- The product with a fixed simplicial set preserves weak homotopy equivalences. -/
theorem isWeakEquivalence_whiskerLeft (A : SSet.{u}) {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (A ◁ f) := by
  intro W _
  -- homotopy classes of maps `A ⊗ K ⟶ W` are homotopy classes of maps `K ⟶ W^A`
  let E : ∀ K : SSet.{u}, HomotopyClass (A ⊗ K) W ≃ HomotopyClass K ((ihom A).obj W) := fun K =>
    Quot.congr ⟨curry, uncurry, uncurry_curry, curry_uncurry⟩ fun φ ψ =>
      nonempty_homotopy_curry_iff φ ψ
  have hE : ∀ c : HomotopyClass (A ⊗ Y) W,
      E X (HomotopyClass.precomp (A ◁ f) W c) =
        HomotopyClass.precomp f ((ihom A).obj W) (E Y c) := by
    intro c
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (curry_natural_left f φ)
  have h := hf ((ihom A).obj W)
  have key : HomotopyClass.precomp (A ◁ f) W =
      (E X).symm ∘ HomotopyClass.precomp f ((ihom A).obj W) ∘ E Y := by
    funext c
    exact ((E X).symm_apply_eq.2 (hE c).symm).symm
  rw [key]
  exact (E X).symm.bijective.comp (h.comp (E Y).bijective)

/-- The class of weak homotopy equivalences is closed under finite products: the product
`f × g` of two weak homotopy equivalences is a weak homotopy equivalence. -/
theorem isWeakEquivalence_tensorHom {X X' Y Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ⊗ₘ g) := by
  have h₁ : IsWeakEquivalence (f ▷ Y) := by
    have e : f ▷ Y = (β_ X Y).hom ≫ (Y ◁ f) ≫ (β_ Y X').hom := by
      rw [BraidedCategory.braiding_naturality_right, SymmetricCategory.symmetry_assoc]
    rw [e]
    exact (isWeakEquivalence_iso (β_ X Y)).comp
      ((isWeakEquivalence_whiskerLeft Y hf).comp (isWeakEquivalence_iso (β_ Y X')))
  rw [tensorHom_def]
  exact h₁.comp (isWeakEquivalence_whiskerLeft X' hg)

end Cartesian

/-! ### Anodyne extensions -/

/-- An anodyne extension (a map with the left lifting property against all Kan fibrations) is a
weak homotopy equivalence. -/
theorem isWeakEquivalence_of_anodyneExtensions {f : X ⟶ Y} (hf : SSet.anodyneExtensions f) :
    IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions hf W

/-- The horn inclusions `Λ[n + 1, i] ⟶ Δ[n + 1]` are weak homotopy equivalences. -/
theorem isWeakEquivalence_horn_ι (n : ℕ) (i : Fin (n + 2)) :
    IsWeakEquivalence (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι :=
  fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions
    (SSet.anodyneExtensions.horn_ι i) W

/-- A weak homotopy equivalence need not have an inverse up to homotopy, not even a one-sided
one. Gluing a `2`-simplex to the boundary `∂Δ[2]` along the horn `Λ[2, 1]` is a weak homotopy
equivalence from `∂Δ[2]`, and no map back is a left inverse of it up to homotopy: a map
`∂Δ[2] ⟶ ∂Δ[2]` in the homotopy class of the identity is the identity, and `∂Δ[2]` has no
`2`-simplex with vertices `0`, `1`, `2`. -/
theorem isWeakEquivalence_and_not_exists_homotopyClass_comp_eq
    (h : (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex) ≤ ∂Δ[2]) :
    IsWeakEquivalence (pushout.inr (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
        (SSet.Subcomplex.homOfLE h)) ∧
      ¬ ∃ r : pushout (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι (SSet.Subcomplex.homOfLE h) ⟶
          (∂Δ[2] : SSet.{u}),
        HomotopyClass.mk (pushout.inr (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
          (SSet.Subcomplex.homOfLE h) ≫ r) = HomotopyClass.mk (𝟙 (∂Δ[2] : SSet.{u})) :=
  ⟨fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions
    anodyneExtensions_pushout_inr_hornBoundaryIncl W, not_exists_homotopyClass_inr_comp_eq⟩

/-! ### A map that is not a weak homotopy equivalence -/

/-- The inclusion of the empty simplicial set into a simplicial set with a vertex is not a weak
homotopy equivalence: the empty simplicial set is a Kan complex, its identity is a map to it
from the empty simplicial set, and a simplicial set with a vertex has no map to it. -/
theorem not_isWeakEquivalence_bot_ι (X : SSet.{u}) (x : X _⦋0⦌) :
    ¬ IsWeakEquivalence (⊥ : X.Subcomplex).ι := by
  intro h
  have := kanComplex_of_isEmpty ((⊥ : X.Subcomplex) : SSet.{u})
  obtain ⟨c, _⟩ := (h ((⊥ : X.Subcomplex) : SSet.{u})).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  exact isEmptyElim (g.app _ x)

/-! ### Connected components and discrete simplicial sets -/

/-- A weak homotopy equivalence induces a bijection on connected components. -/
theorem bijective_mapπ₀_of_isWeakEquivalence {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    Function.Bijective (SSet.mapπ₀ f) :=
  bijective_mapπ₀_of_bijective_precomp (fun S => hf (discrete.obj S))

/-- A map between discrete simplicial sets (constant simplicial objects on sets) is a weak
homotopy equivalence exactly when the function between the sets is bijective. For instance
the map from two points to one point is not a weak homotopy equivalence. -/
theorem isWeakEquivalence_const_map_iff {S T : Type u} (f : S → T) :
    IsWeakEquivalence ((SimplicialObject.const (Type u)).map (↾f)) ↔ Function.Bijective f :=
  bijective_precomp_discrete_map_iff f

/-- Connected components do not decide weak homotopy equivalence: for every non-trivial group the
map from its nerve to the point is bijective on connected components and is not a weak homotopy
equivalence. -/
theorem exists_bijective_mapπ₀_not_isWeakEquivalence (G : Type u) [Group G] [Nontrivial G] :
    ∃ a : nerve (SingleObj G) ⟶ (SimplicialObject.const (Type u)).obj PUnit.{u + 1},
      Function.Bijective (SSet.mapπ₀ a) ∧ ¬ IsWeakEquivalence a := by
  let a : nerve (SingleObj G) ⟶ discrete.obj PUnit.{u + 1} :=
    discreteHomEquiv.symm fun _ => PUnit.unit
  have hsub : Subsingleton (SSet.π₀ (nerve (SingleObj G))) := by
    refine ⟨fun c c' => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c'
    exact congrArg SSet.π₀.mk (nerveEquiv.injective (Subsingleton.elim _ _))
  have : Subsingleton (SSet.π₀ (discrete.obj PUnit.{u + 1})) :=
    (π₀DiscreteEquiv PUnit.{u + 1}).subsingleton
  exact ⟨a, ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨SSet.π₀.mk (nerveEquiv.symm (SingleObj.star G)), Subsingleton.elim _ _⟩⟩,
    not_isWeakEquivalence_nerve_singleObj_to_discrete G a⟩

/-! ### Kan complexes -/

/-- A weak homotopy equivalence between Kan complexes is a homotopy equivalence: it has a
two-sided inverse up to homotopy. -/
theorem exists_homotopyInverse_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    ∃ g : Y ⟶ X, HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (𝟙 X) ∧
      HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 Y) :=
  HomotopyClass.exists_homotopyInverse f (hf X).2 (hf Y).1

end HigherCat
