import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.DerivedGeometry.IndProper.Adjointable
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares

/-!
# Calculus of universally left adjointable maps of prestacks

A map is left adjointable at a point of its target when pullback to the fibre product with this
point has universal arrows out of all sheaves which every change of the point keeps universal.
This passes to base changes and to composites, so universally left adjointable maps are stable
under base change, and are closed under composition where the first map is left adjointable at
all points.

## Main definitions and results

* `DerivedGeometry.Prestack.IsKeptUniversal`: an arrow stays universal after a square of
  pullbacks.
* `DerivedGeometry.Prestack.IsLeftAdjointableAt f g`: left adjointability at one point.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.baseChange`: base change.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.comp`: composition.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S T S' T' X U V W : Prestack k}

/-- Pullback of sheaves along a map, on homotopy categories. -/
abbrev sheafPullback (φ : S ⟶ T) : qcohHo.obj (op T) ⥤ qcohHo.obj (op S) :=
  (qcohHo.map φ.op).toFunctor

/-- Pullback along a composite. -/
theorem sheafPullback_comp (φ : S ⟶ T) (ψ : T ⟶ W) :
    sheafPullback (φ ≫ ψ) = sheafPullback ψ ⋙ sheafPullback φ := by
  rw [sheafPullback, op_comp, qcohHo.map_comp, Cat.Hom.comp_toFunctor]

/-- A commutative square of maps gives one of pullbacks. -/
theorem sheafPullback_square {v : S' ⟶ S} {a : S ⟶ T} {a' : S' ⟶ T'} {w : T' ⟶ T}
    (h : v ≫ a = a' ≫ w) :
    sheafPullback a ⋙ sheafPullback v = sheafPullback w ⋙ sheafPullback a' := by
  rw [← sheafPullback_comp, ← sheafPullback_comp, h]

/-- The arrow `η` stays universal after the square `h`. -/
def IsKeptUniversal {v : S' ⟶ S} {a : S ⟶ T} {a' : S' ⟶ T'} {w : T' ⟶ T}
    (h : v ≫ a = a' ≫ w) {M : qcohHo.obj (op S)} {N : qcohHo.obj (op T)}
    (η : M ⟶ (sheafPullback a).obj N) : Prop :=
  (sheafPullback a').IsUniversalArrowTo
    ((sheafPullback v).map η ≫
      eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square h) N))

/-- The map `f` is *left adjointable at* `g` when every sheaf on the fibre product has a universal
arrow to the pullbacks from the path replacement of `g` which every change of `g` keeps
universal. -/
def IsLeftAdjointableAt (f : X ⟶ V) (g : U ⟶ V) : Prop :=
  ∀ M : qcohHo.obj (op (fibreProduct f g)), ∃ (N : qcohHo.obj (op (pathReplacement g)))
    (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement f g)).obj N),
    (sheafPullback (fibreProduct.toPathReplacement f g)).IsUniversalArrowTo η ∧
      ∀ (U' : Prestack k) (r : U' ⟶ U) (g' : U' ⟶ V) (h : r ≫ g = g'),
        IsKeptUniversal (toPathReplacement_mapRight f r h).symm η

/-- Universal left adjointability, in terms of universal arrows. -/
theorem isUniversallyLeftAdjointable_iff {f : X ⟶ V} :
    IsUniversallyLeftAdjointable f ↔ ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V)
      (M : qcohHo.obj (op (fibreProduct f t))), ∃ (N : qcohHo.obj (op (pathReplacement t)))
      (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement f t)).obj N),
      (sheafPullback (fibreProduct.toPathReplacement f t)).IsUniversalArrowTo η ∧
        ∀ (A' : (animatedAlgebras k) _⦋0⦌) (r : Spec A' ⟶ Spec A) (t' : Spec A' ⟶ V)
          (h : r ≫ t = t'), IsKeptUniversal (toPathReplacement_mapRight f r h).symm η := by
  simp only [IsUniversallyLeftAdjointable, IsKeptUniversal, Functor.IsUniversalArrowTo,
    Category.assoc]

/-- A map which is left adjointable at all affine points is universally left adjointable. -/
theorem IsUniversallyLeftAdjointable.of_forall {f : X ⟶ V}
    (h : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V), IsLeftAdjointableAt f t) :
    IsUniversallyLeftAdjointable f :=
  isUniversallyLeftAdjointable_iff.2 fun A t M => by
    obtain ⟨N, η, hη, hk⟩ := h A t M
    exact ⟨N, η, hη, fun A' r t' hr => hk _ r t' hr⟩

/-- Along a cube whose connecting maps give equivalences of sheaves, an arrow is kept universal
on one side exactly when it is on the other. -/
theorem isKeptUniversal_cube_iff {S₁ T₁ S₁' T₁' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T}
    {a' : S' ⟶ T'} {w : T' ⟶ T} {v₁ : S₁' ⟶ S₁} {a₁ : S₁ ⟶ T₁} {a₁' : S₁' ⟶ T₁'} {w₁ : T₁' ⟶ T₁}
    {κ : S₁ ⟶ S} {ι : T₁ ⟶ T} {κ' : S₁' ⟶ S'} {ι' : T₁' ⟶ T'}
    [(sheafPullback κ').IsEquivalence] [(sheafPullback ι').IsEquivalence]
    (h : v ≫ a = a' ≫ w) (h₁ : v₁ ≫ a₁ = a₁' ≫ w₁) (hκ : κ ≫ a = a₁ ≫ ι)
    (hκ' : κ' ≫ a' = a₁' ≫ ι') (hv : κ' ≫ v = v₁ ≫ κ) (hw : ι' ≫ w = w₁ ≫ ι)
    {M : qcohHo.obj (op S)} {N : qcohHo.obj (op T)} (η : M ⟶ (sheafPullback a).obj N) :
    IsKeptUniversal h₁ ((sheafPullback κ).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square hκ) N)) ↔
      IsKeptUniversal h η :=
  Functor.IsUniversalArrowTo.map_cube_iff (sheafPullback_square h) (sheafPullback_square h₁)
    (sheafPullback_square hκ) (sheafPullback_square hκ') (sheafPullback_square hv)
    (sheafPullback_square hw) η

/-- Universal arrows for the change of the first factor and for the second map compose to one
for the composite. -/
theorem exists_universalArrow_comp {f : X ⟶ W} {g : W ⟶ V} {t : S ⟶ V}
    {M : qcohHo.obj (op (fibreProduct (f ≫ g) t))} {P : qcohHo.obj (op (fibreProduct g t))}
    {σ : M ⟶ (sheafPullback (fibreProduct.mapLeft f rfl)).obj P}
    (hσ : (sheafPullback (fibreProduct.mapLeft f rfl)).IsUniversalArrowTo σ)
    {N : qcohHo.obj (op (pathReplacement t))}
    {η : P ⟶ (sheafPullback (fibreProduct.toPathReplacement g t)).obj N}
    (hη : (sheafPullback (fibreProduct.toPathReplacement g t)).IsUniversalArrowTo η) :
    ∃ ζ : M ⟶ (sheafPullback (fibreProduct.toPathReplacement (f ≫ g) t)).obj N,
      (sheafPullback (fibreProduct.toPathReplacement (f ≫ g) t)).IsUniversalArrowTo ζ ∧
        ∀ (S' : Prestack k) (r : S' ⟶ S) (t' : S' ⟶ V) (h : r ≫ t = t'),
          IsKeptUniversal (fibreProduct.mapLeft_mapRight f g r h).symm σ →
            IsKeptUniversal (toPathReplacement_mapRight g r h).symm η →
              IsKeptUniversal (toPathReplacement_mapRight (f ≫ g) r h).symm ζ := by
  have h₀ : ∀ {S : Prestack k} (t : S ⟶ V),
      sheafPullback (fibreProduct.toPathReplacement (f ≫ g) t) =
        sheafPullback (fibreProduct.toPathReplacement g t) ⋙
          sheafPullback (fibreProduct.mapLeft f rfl) := fun t => by
    rw [← sheafPullback_comp, fibreProduct.mapLeft_toPathReplacement]
  exact ⟨_, Functor.IsUniversalArrowTo.of_comp (h₀ t) hσ hη, fun S' r t' h hσk hηk =>
    (Functor.IsUniversalArrowTo.map_of_comp (h₀ t) (h₀ t')
      (sheafPullback_square (toPathReplacement_mapRight g r h).symm)
      (sheafPullback_square (fibreProduct.mapLeft_mapRight f g r h).symm)
      (sheafPullback_square (toPathReplacement_mapRight (f ≫ g) r h).symm) hσk η).2 hηk⟩

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- Universal arrows at the composite point give those at the point for the base change, and the
changes of the point keep them. -/
theorem exists_universalArrow_snd {f : X ⟶ V} {g : U ⟶ V} (t : S ⟶ U)
    {M : qcohHo.obj (op (fibreProduct (fibreProduct.snd f g) t))}
    {N₁ : qcohHo.obj (op (pathReplacement (t ≫ g)))}
    {η₁ : (sheafPullback (fibreProduct.pasteSnd f g t)).obj M ⟶
      (sheafPullback (fibreProduct.toPathReplacement f (t ≫ g))).obj N₁}
    (hη₁ : (sheafPullback (fibreProduct.toPathReplacement f (t ≫ g))).IsUniversalArrowTo η₁) :
    ∃ (N : qcohHo.obj (op (pathReplacement t)))
      (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement (fibreProduct.snd f g) t)).obj N),
      (sheafPullback (fibreProduct.toPathReplacement (fibreProduct.snd f g) t)).IsUniversalArrowTo
          η ∧
        ∀ (S' : Prestack k) (r : S' ⟶ S) (t' : S' ⟶ U) (h : r ≫ t = t')
          (h₁ : r ≫ t ≫ g = t' ≫ g),
          IsKeptUniversal (toPathReplacement_mapRight f r h₁).symm η₁ →
            IsKeptUniversal (toPathReplacement_mapRight (fibreProduct.snd f g) r h).symm η := by
  have := isEquivalence_qcohHo_map_pasteSnd f g t
  have := isEquivalence_qcohHo_map_snd_incl g t
  obtain ⟨N, η, i, hη, e⟩ := Functor.IsUniversalArrowTo.exists_of_map
    (sheafPullback_square (fibreProduct.pasteSnd_toPathReplacement f g t)) hη₁
  refine ⟨N, η, hη, fun S' r t' h h₁ hk => ?_⟩
  have := isEquivalence_qcohHo_map_pasteSnd f g t'
  have := isEquivalence_qcohHo_map_snd_incl g t'
  rw [← isKeptUniversal_cube_iff _ (toPathReplacement_mapRight f r h₁).symm
    (fibreProduct.pasteSnd_toPathReplacement f g t)
    (fibreProduct.pasteSnd_toPathReplacement f g t') (fibreProduct.pasteSnd_mapRight f g r h h₁)
    (fibreProduct.snd_incl_mapRight g r h h₁) η, e]
  exact (Functor.IsUniversalArrowTo.map_postcomp_iff
    (sheafPullback_square (toPathReplacement_mapRight f r h₁).symm) i.hom η₁).2 hk

/-- Left adjointability passes to base changes. -/
theorem IsLeftAdjointableAt.baseChange {f : X ⟶ V} {g : U ⟶ V} {t : S ⟶ U}
    (hf : IsLeftAdjointableAt f (t ≫ g)) : IsLeftAdjointableAt (fibreProduct.snd f g) t := by
  intro M
  obtain ⟨N₁, η₁, hη₁, hk⟩ := hf ((sheafPullback (fibreProduct.pasteSnd f g t)).obj M)
  obtain ⟨N, η, hη, h⟩ := exists_universalArrow_snd t hη₁
  exact ⟨N, η, hη, fun S' r t' hr => h S' r t' hr (by rw [← hr, Category.assoc]) (hk S' r _ _)⟩

/-- **Universally left adjointable maps are stable under base change.** -/
theorem IsUniversallyLeftAdjointable.baseChange {f : X ⟶ V}
    (hf : IsUniversallyLeftAdjointable f) (g : U ⟶ V) :
    IsUniversallyLeftAdjointable (fibreProduct.snd f g) :=
  isUniversallyLeftAdjointable_iff.2 fun A t M => by
    obtain ⟨N₁, η₁, hη₁, hk⟩ := isUniversallyLeftAdjointable_iff.1 hf A (t ≫ g)
      ((sheafPullback (fibreProduct.pasteSnd f g t)).obj M)
    obtain ⟨N, η, hη, h⟩ := exists_universalArrow_snd t hη₁
    exact ⟨N, η, hη, fun A' r t' hr =>
      h _ r t' hr (by rw [← hr, Category.assoc]) (hk A' r _ _)⟩

/-- Left adjointability at the projection gives universal arrows for the change of the first
factor, and changes of the point keep them. -/
theorem IsLeftAdjointableAt.exists_universalArrow_mapLeft {f : X ⟶ W} {g : W ⟶ V} {t : S ⟶ V}
    (hf : IsLeftAdjointableAt f (fibreProduct.fst g t))
    (M : qcohHo.obj (op (fibreProduct (f ≫ g) t))) :
    ∃ (P : qcohHo.obj (op (fibreProduct g t)))
      (σ : M ⟶ (sheafPullback (fibreProduct.mapLeft f rfl)).obj P),
      (sheafPullback (fibreProduct.mapLeft f rfl)).IsUniversalArrowTo σ ∧
        ∀ (S' : Prestack k) (r : S' ⟶ S) (t' : S' ⟶ V) (h : r ≫ t = t'),
          IsKeptUniversal (fibreProduct.mapLeft_mapRight f g r h).symm σ := by
  have := isEquivalence_qcohHo_map_pasteFst f g t
  have := isEquivalence_qcohHo_map_incl (fibreProduct.fst g t)
  let K := sheafPullback (fibreProduct.pasteFst f g t)
  let e := K.objObjPreimageIso M
  obtain ⟨N, η, hη, hk⟩ := hf (K.objPreimage M)
  have sq := fibreProduct.pasteFst_toPathReplacement f g t
  refine ⟨(sheafPullback (pathReplacement.incl (fibreProduct.fst g t))).obj N,
    e.inv ≫ K.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square sq) N),
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2 ?_, fun S' r t' h => ?_⟩
  · exact (Functor.IsUniversalArrowTo.map_equivalence_congr_iff (sheafPullback_square sq) η).2 hη
  · have := isEquivalence_qcohHo_map_pasteFst f g t'
    have := isEquivalence_qcohHo_map_incl (fibreProduct.fst g t')
    refine (Functor.IsUniversalArrowTo.map_precomp_iff
      (sheafPullback_square (fibreProduct.mapLeft_mapRight f g r h).symm) _ _).2 ?_
    exact (isKeptUniversal_cube_iff _ (fibreProduct.mapLeft_mapRight f g r h).symm sq
      (fibreProduct.pasteFst_toPathReplacement f g t')
      (fibreProduct.pasteFst_mapRight f g r h)
      (fibreProduct.incl_mapRight (fibreProduct.mapRight_fst r h)) η).2 (hk _ _ _ _)

/-- Left adjointability passes to composites. -/
theorem IsLeftAdjointableAt.comp {f : X ⟶ W} {g : W ⟶ V} {t : S ⟶ V}
    (hf : IsLeftAdjointableAt f (fibreProduct.fst g t)) (hg : IsLeftAdjointableAt g t) :
    IsLeftAdjointableAt (f ≫ g) t := by
  intro M
  obtain ⟨P, σ, hσ, hσk⟩ := hf.exists_universalArrow_mapLeft M
  obtain ⟨N, η, hη, hηk⟩ := hg P
  obtain ⟨ζ, hζ, h⟩ := exists_universalArrow_comp hσ hη
  exact ⟨N, ζ, hζ, fun S' r t' hr => h S' r t' hr (hσk S' r t' hr) (hηk S' r t' hr)⟩

/-- **Universally left adjointable maps compose**, when the first is left adjointable at all
points. -/
theorem IsUniversallyLeftAdjointable.comp {f : X ⟶ W} {g : W ⟶ V}
    (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V),
      IsLeftAdjointableAt f (fibreProduct.fst g t))
    (hg : IsUniversallyLeftAdjointable g) : IsUniversallyLeftAdjointable (f ≫ g) :=
  isUniversallyLeftAdjointable_iff.2 fun A t M => by
    obtain ⟨P, σ, hσ, hσk⟩ := (hf A t).exists_universalArrow_mapLeft M
    obtain ⟨N, η, hη, hηk⟩ := isUniversallyLeftAdjointable_iff.1 hg A t P
    obtain ⟨ζ, hζ, h⟩ := exists_universalArrow_comp hσ hη
    exact ⟨N, ζ, hζ, fun A' r t' hr => h _ r t' hr (hσk _ r t' hr) (hηk A' r t' hr)⟩

end DerivedGeometry.Prestack
