import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.ComparisonTheorems.LocalObject.TargetInvariance
import Canon.Lemmas.HigherCat.ObjectwiseFactorization
import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# The fibrant objects of a localisation of diagrams of simplicial sets

Let `S` be any class of maps of diagrams of simplicial sets. The injectively fibrant diagrams into
which every map of `S` induces a weak equivalence of mapping spaces are the diagrams whose map to
the terminal one lifts against the monomorphisms that are `S`-local equivalences. No localised model
structure has to exist for this.

Restriction along a monomorphism into an injectively fibrant diagram is a Kan fibration, so that
maps to a local fibrant diagram extend along monomorphisms that are local equivalences. Conversely
the pushout-product of such a monomorphism with a monomorphism of simplicial sets is again one,
since mapping spaces turn pushouts into pullbacks; so restriction along it into a diagram with the
lifting property is a trivial fibration. The mapping cylinder reduces the maps of `S` to
monomorphisms.

## Main results

* `ComparisonTheorems.LocalObject.injectiveCofibrations_initial_to`: every diagram is cofibrant.
* `ComparisonTheorems.LocalObject.isLocal_iff_localFibrations`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open SimplicialPresheaf HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace ComparisonTheorems.LocalObject

variable {J : Type u} [SmallCategory J] {A B Z : J ⥤ SSet.{u}} {K L M N : SSet.{u}}

/-- The pushout-product of a map of diagrams with an acyclic monomorphism of simplicial sets is a
levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_box_app_right (f : A ⟶ B) {k : K ⟶ L} [Mono k] (hk : IsWeakEquivalence k)
    (j : J) : IsWeakEquivalence ((box f k).app j) := by
  let a := Functor.whiskerLeft A ((tensoringRight SSet.{u}).map k)
  let b := Functor.whiskerRight f (tensorRight K)
  have : Mono (a.app j) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa [a] using w =≫ CartesianMonoidalCategory.fst _ _)
    ((cancel_mono k).1 (by simpa [a] using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have : Mono (((evaluation J SSet.{u}).obj j).map a) := inferInstanceAs (Mono (a.app j))
  have h₁ := isWeakEquivalence_inr_of_isPushout
    ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)) (hk.tensor_left (A.obj j))
  refine IsWeakEquivalence.of_comp_left h₁ ?_
  change IsWeakEquivalence ((pushout.inr a b ≫ box f k).app j)
  rw [box, pushout.inr_desc]
  exact hk.tensor_left (B.obj j)

/-- Restriction along a monomorphism into an injectively fibrant diagram is a Kan fibration. -/
theorem fibration_precomp (f : A ⟶ B) [Mono f] (hZ : injectiveFibrations J (terminal.from Z)) :
    Fibration (mappingSpacePrecomp f Z) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  have : Mono i := SSet.modelCategoryQuillen.J_le_monomorphisms _ hi
  have := mono_box f i
  refine hasLiftingProperty_of_box f i fun u ↦ exists_extension hZ _
    (isWeakEquivalence_box_app_right f (.of_anodyneExtensions ?_)) u
  rw [SSet.anodyneExtensions_eq_llp_rlp]
  exact MorphismProperty.le_llp_rlp _ _ hi

/-- Restriction along a monomorphism into an injectively fibrant diagram is a trivial fibration as
soon as it is a weak equivalence. -/
theorem rlp_precomp_of_weakEquivalences (f : A ⟶ B) [Mono f]
    (hZ : injectiveFibrations J (terminal.from Z))
    (hf : SSet.weakEquivalences (mappingSpacePrecomp f Z)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingSpacePrecomp f Z) :=
  have := fibration_precomp f hZ
  TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    ((weakEquivalences_iff_isWeakEquivalence _).1 hf)

/-- The products of a diagram with two simplicial sets are associative. -/
def tensorIso (A : J ⥤ SSet.{u}) (K N : SSet.{u}) :
    A ⋙ tensorRight (K ⊗ N) ≅ (A ⋙ tensorRight K) ⋙ tensorRight N :=
  NatIso.ofComponents fun j ↦ (α_ (A.obj j) K N).symm

/-- Maps `N ⟶ Map(A × K, Z)` are maps `K × N ⟶ Map(A, Z)`. -/
def tensorEquiv : (N ⟶ mappingSpace (A ⋙ tensorRight K) Z) ≃ (K ⊗ N ⟶ mappingSpace A Z) :=
  homEquiv.trans ((tensorIso A K N).homFromEquiv.symm.trans homEquiv.symm)

/-- The correspondence in terms of families of maps. -/
theorem homEquiv_tensorEquiv (v : N ⟶ mappingSpace (A ⋙ tensorRight K) Z) :
    homEquiv (tensorEquiv v) = (tensorIso A K N).hom ≫ homEquiv v :=
  homEquiv.apply_symm_apply _

/-- The correspondence is natural in the simplicial set. -/
theorem tensorEquiv_comp (m : M ⟶ N) (v : N ⟶ mappingSpace (A ⋙ tensorRight K) Z) :
    tensorEquiv (m ≫ v) = K ◁ m ≫ tensorEquiv v := by
  refine homEquiv.injective ?_
  rw [homEquiv_tensorEquiv, homEquiv_comp, homEquiv_comp, homEquiv_tensorEquiv]
  ext j : 2
  simp [tensorIso]

/-- The correspondence is natural in the diagram. -/
theorem tensorEquiv_precomp (f : A ⟶ B) (v : N ⟶ mappingSpace (B ⋙ tensorRight K) Z) :
    tensorEquiv (v ≫ mappingSpacePrecomp (Functor.whiskerRight f (tensorRight K)) Z) =
      tensorEquiv v ≫ mappingSpacePrecomp f Z := by
  refine homEquiv.injective ?_
  rw [homEquiv_tensorEquiv, homEquiv_precomp, homEquiv_precomp, homEquiv_tensorEquiv]
  ext j : 2
  simp [tensorIso]

/-- Restriction along the product of a map with a simplicial set is a trivial fibration if
restriction along the map is one. -/
theorem rlp_precomp_tensor {f : A ⟶ B}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingSpacePrecomp f Z))
    (K : SSet.{u}) : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (mappingSpacePrecomp (Functor.whiskerRight f (tensorRight K)) Z) := fun M N m hm ↦ by
  have : Mono m := hm
  have : Mono (K ◁ m) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
    ((cancel_mono m).1 (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have := hf (K ◁ m) this
  refine ⟨fun {u v} sq ↦ ?_⟩
  have sq' : CommSq (tensorEquiv u) (K ◁ m) (mappingSpacePrecomp f Z) (tensorEquiv v) :=
    ⟨by rw [← tensorEquiv_precomp, ← tensorEquiv_comp, sq.w]⟩
  exact CommSq.HasLift.mk' ⟨tensorEquiv.symm sq'.lift,
    tensorEquiv.injective (by rw [tensorEquiv_comp, Equiv.apply_symm_apply, sq'.fac_left]),
    tensorEquiv.injective (by rw [tensorEquiv_precomp, Equiv.apply_symm_apply, sq'.fac_right])⟩

/-- Mapping spaces turn pushouts of diagrams into pullbacks. -/
theorem isPullback_precomp {P Q P' Q' : J ⥤ SSet.{u}} {t : P ⟶ P'} {g : P ⟶ Q} {g' : P' ⟶ Q'}
    {t' : Q ⟶ Q'} (sq : IsPushout t g g' t') (Z : J ⥤ SSet.{u}) :
    IsPullback (mappingSpacePrecomp g' Z) (mappingSpacePrecomp t' Z) (mappingSpacePrecomp t Z)
      (mappingSpacePrecomp g Z) := by
  have w : mappingSpacePrecomp g' Z ≫ mappingSpacePrecomp t Z =
      mappingSpacePrecomp t' Z ≫ mappingSpacePrecomp g Z := by
    rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, ← SSet.KanHomotopy.mappingSpacePrecomp_comp,
      sq.w]
  have sq' (N : SSet.{u}) :=
    sq.map ((Functor.whiskeringRight J SSet.{u} SSet.{u}).obj (tensorRight N))
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ homEquiv.symm ((sq' s.pt).desc (homEquiv s.fst) (homEquiv s.snd) ?_)) ?_ ?_ ?_⟩⟩
  · have h := congrArg homEquiv s.condition
    rwa [homEquiv_precomp, homEquiv_precomp] at h
  · intro s
    refine homEquiv.injective ?_
    rw [homEquiv_precomp, Equiv.apply_symm_apply]
    exact (sq' s.pt).inl_desc _ _ _
  · intro s
    refine homEquiv.injective ?_
    rw [homEquiv_precomp, Equiv.apply_symm_apply]
    exact (sq' s.pt).inr_desc _ _ _
  · intro s m h₁ h₂
    refine homEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    refine (sq' s.pt).hom_ext ?_ ?_
    · rw [(sq' s.pt).inl_desc, ← h₁, homEquiv_precomp]
      rfl
    · rw [(sq' s.pt).inr_desc, ← h₂, homEquiv_precomp]
      rfl

/-! ### Local equivalences -/

variable {S : MorphismProperty (J ⥤ SSet.{u})}

/-- The pushout-product of a monomorphism that is a local equivalence with a monomorphism of
simplicial sets is a local equivalence. -/
theorem localWeakEquivalences_box {f : A ⟶ B} [Mono f] (hf : localWeakEquivalences S f)
    (k : K ⟶ L) : localWeakEquivalences S (box f k) := fun Z hZ ↦ by
  have h := rlp_precomp_of_weakEquivalences f hZ.1 (hf Z hZ)
  let a := Functor.whiskerLeft A ((tensoringRight SSet.{u}).map k)
  let b := Functor.whiskerRight f (tensorRight K)
  have h₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (mappingSpacePrecomp (pushout.inl a b) Z) :=
    MorphismProperty.of_isPullback (isPullback_precomp (IsPushout.of_hasPushout a b) Z).flip
      (rlp_precomp_tensor h K)
  have h₂ : pushout.inl a b ≫ box f k = Functor.whiskerRight f (tensorRight L) :=
    pushout.inl_desc _ _ _
  refine (weakEquivalences_iff_isWeakEquivalence _).2 (IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_rlp_monomorphisms h₁) ?_)
  rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, h₂]
  exact isWeakEquivalence_of_rlp_monomorphisms (rlp_precomp_tensor h L)

/-- Levelwise weak homotopy equivalences are local equivalences. -/
theorem localWeakEquivalences_of_injectiveWeakEquivalences {f : A ⟶ B}
    (hf : injectiveWeakEquivalences J f) : localWeakEquivalences S f := fun _ hZ ↦
  (weakEquivalences_iff_isWeakEquivalence _).2 (isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hf j)) hZ.1)

/-! ### The mapping cylinder -/

open ObjectwiseCylinder in
/-- Every map of diagrams is a monomorphism into its mapping cylinder followed by a levelwise weak
homotopy equivalence. -/
theorem exists_mono_factorization (s : A ⟶ B) :
    ∃ (M : J ⥤ SSet.{u}) (i : A ⟶ M) (r : M ⟶ B), Mono i ∧
      (∀ j, IsWeakEquivalence (r.app j)) ∧ i ≫ r = s := by
  let inl := pushout.inl (endOne A) s
  let inr := pushout.inr (endOne A) s
  let r : pushout (endOne A) s ⟶ B := pushout.desc (projection A ≫ s) (𝟙 B) (by ext j l x; rfl)
  have sq j : IsPushout (SSet.ι₁ : A.obj j ⟶ _) (s.app j) (inl.app j) (inr.app j) :=
    (IsPushout.of_hasPushout (endOne A) s).map ((evaluation _ SSet.{u}).obj j)
  refine ⟨_, endZero A ≫ inl, r, ?_, fun j ↦ ?_, ?_⟩
  · have : ∀ j, Mono ((endZero A ≫ inl).app j) := fun j ↦ by
      have : ∀ l, Mono (((endZero A ≫ inl).app j).app l) := fun l ↦ by
        -- the first vertex of the interval coordinate tells the two ends of the cylinder apart
        let f : (A.obj j ⊗ Δ[1]).obj l ⟶ Option ((A.obj j).obj l) :=
          ↾fun z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 0 then some z.1 else none
        obtain ⟨d, hd, -⟩ := ((sq j).map ((evaluation _ (Type u)).obj l)).exists_desc f
          (↾fun _ ↦ none) (by
            refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
            exact if_neg (t := some a) (show ¬ ((1 : Fin 2) = 0) by decide))
        refine (mono_iff_injective _).2 fun x y e ↦ Option.some_injective _ ?_
        have key (a) : d (((endZero A ≫ inl).app j).app l a) = some a :=
          (ConcreteCategory.congr_hom hd _).trans
            (if_pos (e := none) (show (0 : Fin 2) = 0 from rfl))
        exact (key x).symm.trans ((congrArg (fun z ↦ d z) e).trans (key y))
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  · have : Mono (SSet.ι₁ : A.obj j ⟶ A.obj j ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
    refine (isWeakEquivalence_inr_of_isPushout (sq j) (isWeakEquivalence_ι₁ _)).of_comp_left ?_
    rw [← NatTrans.comp_app, show inr ≫ r = 𝟙 B from pushout.inr_desc _ _ _]
    exact isWeakEquivalence_id _
  · rw [Category.assoc, show inl ≫ r = projection A ≫ s from pushout.inl_desc _ _ _]
    rfl

/-! ### Cofibrant and fibrant objects -/

/-- Every diagram is cofibrant: the map from the initial diagram is a levelwise monomorphism. -/
theorem injectiveCofibrations_initial_to (A : J ⥤ SSet.{u}) :
    injectiveCofibrations J (initial.to A) := fun j ↦ by
  have h : ∀ n, Mono (((initial.to A).app j).app n) := fun n ↦ by
    have := DiscretePresheaf.isEmpty_initial_obj (J := J) j n
    exact (mono_iff_injective _).2 fun a ↦ this.elim a
  exact NatTrans.mono_of_mono_app _

/-- If restriction along a map into `Z` is a trivial fibration, then maps to `Z` extend along it. -/
theorem exists_extension_of_rlp_precomp {f : A ⟶ B}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingSpacePrecomp f Z)) (g : A ⟶ Z) :
    ∃ h : B ⟶ Z, f ≫ h = g := by
  have := hf (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (mappingSpacePrecomp f Z) (SSet.yonedaEquiv.symm (vertex g)) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨h, hh⟩ := vertex.surjective (SSet.yonedaEquiv sq.lift)
  refine ⟨h, vertex.injective ?_⟩
  rw [← precomp_vertex, hh, ← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- **The fibrant objects of the localisation are the local fibrant objects.** A diagram is
injectively fibrant and `S`-local exactly when its map to the terminal diagram lifts against the
monomorphisms that are `S`-local equivalences. -/
theorem isLocal_iff_localFibrations (S : MorphismProperty (J ⥤ SSet.{u})) (Z : J ⥤ SSet.{u}) :
    IsLocal S Z ↔ localFibrations S (terminal.from Z) := by
  constructor
  · rintro hZ A B f ⟨hf, hf'⟩
    have : ∀ j, Mono (f.app j) := hf
    have : Mono f := NatTrans.mono_of_mono_app _
    refine ⟨fun {u v} sq ↦ ?_⟩
    obtain ⟨h, hh⟩ := exists_extension_of_rlp_precomp
      (rlp_precomp_of_weakEquivalences f hZ.1 (hf' Z hZ)) u
    exact CommSq.HasLift.mk' ⟨h, hh, terminal.hom_ext _ _⟩
  · intro hZ
    have hfib : injectiveFibrations J (terminal.from Z) := fun A B f hf ↦
      hZ f ⟨hf.1, localWeakEquivalences_of_injectiveWeakEquivalences hf.2⟩
    refine ⟨hfib, fun A B s hs ↦ ?_⟩
    obtain ⟨M, i, r, _, hr, rfl⟩ := exists_mono_factorization s
    have hi : localWeakEquivalences S i := fun Z' hZ' ↦ by
      have h := hZ'.2 (i ≫ r) hs
      rw [SSet.KanHomotopy.mappingSpacePrecomp_comp, weakEquivalences_iff_isWeakEquivalence] at h
      exact (weakEquivalences_iff_isWeakEquivalence _).2
        (IsWeakEquivalence.of_comp_left
          (isWeakEquivalence_mappingSpacePrecomp_of_app hr hZ'.1) h)
    rw [SSet.KanHomotopy.mappingSpacePrecomp_comp, weakEquivalences_iff_isWeakEquivalence]
    refine (isWeakEquivalence_mappingSpacePrecomp_of_app hr hfib).comp
      (isWeakEquivalence_of_rlp_monomorphisms fun K L k hk ↦ ?_)
    have : Mono k := hk
    have := mono_box i k
    refine hasLiftingProperty_of_box i k fun u ↦ ?_
    have := hZ (box i k) ⟨fun j ↦ inferInstance, localWeakEquivalences_box hi k⟩
    have sq : CommSq u (box i k) (terminal.from Z) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

end ComparisonTheorems.LocalObject
