/-
Objects of the centralizer of a dominant central functor that centralize second lifts of
invertible objects.
-/
import Canon.Lemmas.DrinfeldCenter.CentralizerForget
import Canon.Lemmas.DrinfeldCenter.HalfBraidingPair
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Objects of the centralizer of a central functor that centralize a second lift

Let `α : 𝒜 ⥤ DrinfeldCenter F` be a linear braided functor from a semisimple braided category
such that every object of `F` is a retract of the underlying object of some `α X`, and let
`K'` be the centralizer of the essential image of `α`.  Let `g` be an object of `𝒜` and `G` an
object of `K'` with the same underlying object as `α g`, a *second lift* of `g`, whose
underlying object is invertible.  If an object `Y` of `K'` centralizes `G`, the half-braidings
of `G` and of `α g` agree at the underlying object of `Y`; at the underlying object of `α S`
they differ by the double braiding of `g` and `S`.  Hence:

* `TensorCat.DrinfeldCenter.eq_zero_of_centralize_of_smul`: no non-zero morphism goes from the
  underlying object of `Y` to that of `α S` when the double braiding of `g` and `S` is a scalar
  other than `1`;
* `TensorCat.DrinfeldCenter.exists_iso_of_centralize`: if the underlying objects of the `α S`,
  for the simple objects `S` that centralize `g`, are underlying objects of values of a
  functor `Φ` to `K'` that is full and faithful to `F`, from an additive category with split
  idempotents, then `Y` is isomorphic to a value of `Φ`.

This is the form, without modules, of the statement that a local module of a commutative
algebra that centralizes an invertible free local module has its simple constituents among the
objects that centralize the generator.
-/

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- Tensoring with an object that has a tensor inverse reflects zero morphisms. -/
theorem eq_zero_of_whiskerLeft_eq_zero {F : Type u} [Category.{v} F] [Preadditive F]
    [MonoidalCategory F] [MonoidalPreadditive F] {W W₀ : F} (e : W₀ ⊗ W ≅ 𝟙_ F) {U V : F}
    (t : U ⟶ V) (h : W ◁ t = 0) : t = 0 := by
  have h1 : (W₀ ⊗ W) ◁ t = 0 := by
    rw [MonoidalCategory.tensor_whiskerLeft, h, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
      comp_zero]
  have h2 : 𝟙_ F ◁ t = e.inv ▷ U ≫ (W₀ ⊗ W) ◁ t ≫ e.hom ▷ V := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  rw [h1, zero_comp, comp_zero, MonoidalCategory.id_whiskerLeft] at h2
  have h3 := congrArg (fun x => (λ_ U).inv ≫ x ≫ (λ_ V).hom) h2
  simpa using h3

variable {k : Type w} [Field k] {F : Type u} [Category.{v} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear k F]
  {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Preadditive 𝒜] [Linear k 𝒜] [MonoidalCategory 𝒜]
  [BraidedCategory 𝒜] (α : 𝒜 ⥤ DrinfeldCenter F) [α.Braided] [α.Linear k]

/-- A linear braided functor to a Drinfeld centre carries a scalar double braiding to the same
scalar: if the double braiding of `g` and `S` is the scalar `c`, the composite of the
half-braidings of `α S` and `α g` at each other's underlying objects is `c`. -/
theorem halfBraiding_comp_halfBraiding_of_smul {g S : 𝒜} {c : k}
    (hc : (β_ g S).hom ≫ (β_ S g).hom = c • 𝟙 (g ⊗ S)) :
    (halfBraiding (α.obj S) ((forget F).obj (α.obj g))).hom ≫
        (halfBraiding (α.obj g) ((forget F).obj (α.obj S))).hom =
      c • 𝟙 ((forget F).obj (α.obj S) ⊗ (forget F).obj (α.obj g)) := by
  have hc' : (β_ S g).hom ≫ (β_ g S).hom = c • 𝟙 (S ⊗ g) := by
    have h1 : (β_ S g).hom ≫ (β_ g S).hom =
        (β_ g S).inv ≫ ((β_ g S).hom ≫ (β_ S g).hom) ≫ (β_ g S).hom := by
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h1, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  have h2 : ∀ X Y : 𝒜, (β_ (α.obj X) (α.obj Y)).hom =
      Functor.LaxMonoidal.μ α X Y ≫ α.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ α Y X := by
    intro X Y
    rw [Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have key : (forget F).map ((β_ (α.obj S) (α.obj g)).hom ≫ (β_ (α.obj g) (α.obj S)).hom) =
      (halfBraiding (α.obj S) ((forget F).obj (α.obj g))).hom ≫
        (halfBraiding (α.obj g) ((forget F).obj (α.obj S))).hom := rfl
  rw [← key, h2, h2, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc,
    ← α.map_comp_assoc, hc', Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
    α.map_id, Category.id_comp, Functor.Monoidal.μ_δ, forget_map_smul, (forget F).map_id]
  rfl

/-- **Morphisms to a charged object vanish.**  Let `G` be an object of the centralizer of the
image of `α` whose underlying object is that of `α g`, up to the isomorphism `u`, and has a
tensor inverse, and let `Y` be an object of that centralizer that centralizes `G`.  If the
double braiding of `g` and `S` is a scalar `c ≠ 1`, every morphism from the underlying object
of `Y` to the underlying object of `α S` is zero. -/
theorem eq_zero_of_centralize_of_smul {G : DrinfeldCenter F} {g : 𝒜}
    (u : (forget F).obj G ≅ (forget F).obj (α.obj g)) (hG : centralizer α.essImage G)
    {G₀ : F} (e : G₀ ⊗ (forget F).obj G ≅ 𝟙_ F) {Y : DrinfeldCenter F}
    (hY : centralizer α.essImage Y) (hYG : Centralize Y G) {S : 𝒜} {c : k}
    (hc : (β_ g S).hom ≫ (β_ S g).hom = c • 𝟙 (g ⊗ S)) (hc1 : c ≠ 1)
    (t : (forget F).obj Y ⟶ (forget F).obj (α.obj S)) : t = 0 := by
  have E1 := (centralize_iff_of_iso u (hY _ (α.obj_mem_essImage g))).1 hYG
  have E2 := whiskerRight_comp_halfBraiding_eq_of_centralize u
    (hG _ (α.obj_mem_essImage S)).symm
  rw [halfBraiding_comp_halfBraiding_of_smul α hc, Linear.comp_smul, Linear.comp_smul,
    Category.comp_id] at E2
  have N1 := halfBraiding_naturality G t
  have N2 := halfBraiding_naturality (α.obj g) t
  set Z := (forget F).obj G ◁ t ≫ (halfBraiding G ((forget F).obj (α.obj S))).hom ≫
    (forget F).obj (α.obj S) ◁ u.hom with hZ
  have hcZ : c • Z = Z := by
    calc c • Z = (forget F).obj G ◁ t ≫ u.hom ▷ (forget F).obj (α.obj S) ≫
          (halfBraiding (α.obj g) ((forget F).obj (α.obj S))).hom := by
          rw [E2, hZ, Linear.comp_smul]
      _ = u.hom ▷ (forget F).obj Y ≫ ((forget F).obj (α.obj g) ◁ t ≫
          (halfBraiding (α.obj g) ((forget F).obj (α.obj S))).hom) := by
          rw [whisker_exchange_assoc]
      _ = (halfBraiding G ((forget F).obj Y)).hom ≫ (forget F).obj Y ◁ u.hom ≫
          t ▷ (forget F).obj (α.obj g) := by
          rw [N2, ← Category.assoc, E1, Category.assoc]
      _ = Z := by
          rw [whisker_exchange, ← Category.assoc, ← N1, Category.assoc]
  have hZ0 : Z = 0 := by
    have h1 : (c - 1) • Z = 0 := by rw [sub_smul, one_smul, hcZ, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hc1)
  have h0 : (forget F).obj G ◁ t = 0 := by
    have h1 : (forget F).obj G ◁ t = Z ≫ (forget F).obj (α.obj S) ◁ u.inv ≫
        (halfBraiding G ((forget F).obj (α.obj S))).inv := by
      rw [hZ]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    rw [h1, hZ0, zero_comp]
  exact eq_zero_of_whiskerLeft_eq_zero e t h0

/-- **Objects of the centralizer that centralize second lifts.**  Let `α : 𝒜 ⥤ Z(F)` be a
linear braided functor from a semisimple braided category such that every object of `F` is a
retract of the underlying object of some `α X`, and `K'` the centralizer of its image.  Let
`g j` be objects of `𝒜` whose double braiding with every simple object is a scalar, and `G j`
objects of `K'` with the underlying objects of the `α (g j)`, up to isomorphisms `u j`, which
have tensor inverses in `F`.  Let `Φ` be an additive functor to the centre, with values in
`K'`, from an additive category with split idempotents, that is full and faithful to `F`, and
suppose that the underlying object of `α S` is the underlying object of a value of `Φ` for
every simple object `S` of `𝒜` that centralizes all the `g j`.  Then every object of `K'` that
centralizes all the `G j` is isomorphic to a value of `Φ`. -/
theorem exists_iso_of_centralize [α.Additive] [IsLocallyFinite k 𝒜] [IsSemisimple 𝒜]
    (hdom : ∀ U : F, ∃ X : 𝒜, Nonempty (Retract U ((forget F).obj (α.obj X))))
    {J : Type*} (g : J → 𝒜) (G : J → DrinfeldCenter F)
    (hG : ∀ j, centralizer α.essImage (G j))
    (u : ∀ j, (forget F).obj (G j) ≅ (forget F).obj (α.obj (g j))) (G₀ : J → F)
    (e : ∀ j, G₀ j ⊗ (forget F).obj (G j) ≅ 𝟙_ F)
    (hsc : ∀ (j : J) (S : 𝒜), Simple S →
      ∃ c : k, (β_ (g j) S).hom ≫ (β_ S (g j)).hom = c • 𝟙 (g j ⊗ S))
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasFiniteBiproducts B]
    [IsIdempotentComplete B] (Φ : B ⥤ DrinfeldCenter F) [Φ.Additive]
    [(Φ ⋙ forget F).Full] [(Φ ⋙ forget F).Faithful]
    (hΦ : ∀ c, centralizer α.essImage (Φ.obj c))
    (hdec : ∀ S : 𝒜, Simple S → (∀ j, Centralize (g j) S) →
      ∃ c : B, Nonempty ((forget F).obj (α.obj S) ≅ (forget F).obj (Φ.obj c)))
    {Y : DrinfeldCenter F} (hY : centralizer α.essImage Y) (hYG : ∀ j, Centralize Y (G j)) :
    ∃ c : B, Nonempty (Y ≅ Φ.obj c) := by
  obtain ⟨X, ⟨r⟩⟩ := hdom ((forget F).obj Y)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨eX⟩⟩ := exists_bicone_simple k X
  -- the component of the retraction at each simple summand of `X`
  have key : ∀ m : Fin n, ∃ (c : B)
      (a : (forget F).obj (α.obj (S m)) ⟶ (forget F).obj (Φ.obj c))
      (a' : (forget F).obj (Φ.obj c) ⟶ (forget F).obj (α.obj (S m))),
      r.i ≫ (forget F).map (α.map (eX.hom ≫ b.π m)) ≫ a ≫ a' =
        r.i ≫ (forget F).map (α.map (eX.hom ≫ b.π m)) := by
    intro m
    by_cases hm : ∀ j, Centralize (g j) (S m)
    · obtain ⟨c, ⟨φ⟩⟩ := hdec (S m) (hS m) hm
      exact ⟨c, φ.hom, φ.inv, by rw [Iso.hom_inv_id, Category.comp_id]⟩
    · push Not at hm
      obtain ⟨j, hj⟩ := hm
      obtain ⟨c, hc⟩ := hsc j (S m) (hS m)
      have hc1 : c ≠ 1 := by
        rintro rfl
        exact hj (by unfold Centralize; rw [hc, one_smul])
      have h0 := eq_zero_of_centralize_of_smul α (u j) (hG j) (e j) hY (hYG j) hc hc1
        (r.i ≫ (forget F).map (α.map (eX.hom ≫ b.π m)))
      refine ⟨⨁ (Fin.elim0 : Fin 0 → B), 0, 0, ?_⟩
      rw [← Category.assoc, h0, zero_comp]
  choose c a a' ha using key
  let i' : (forget F).obj Y ⟶ (Φ ⋙ forget F).obj (⨁ c) :=
    ∑ m, r.i ≫ (forget F).map (α.map (eX.hom ≫ b.π m)) ≫ a m ≫
      (Φ ⋙ forget F).map (biproduct.ι c m)
  let p' : (Φ ⋙ forget F).obj (⨁ c) ⟶ (forget F).obj Y :=
    ∑ m, (Φ ⋙ forget F).map (biproduct.π c m) ≫ a' m ≫
      (forget F).map (α.map (b.ι m ≫ eX.inv)) ≫ r.r
  have h1 : ∀ m, (Φ ⋙ forget F).map (biproduct.ι c m) ≫ (Φ ⋙ forget F).map (biproduct.π c m) =
      𝟙 _ := fun m => by
    rw [← (Φ ⋙ forget F).map_comp, biproduct.ι_π_self, (Φ ⋙ forget F).map_id]
  have h2 : ∀ m m', m ≠ m' →
      (Φ ⋙ forget F).map (biproduct.ι c m) ≫ (Φ ⋙ forget F).map (biproduct.π c m') = 0 :=
    fun m m' h => by
      rw [← (Φ ⋙ forget F).map_comp, biproduct.ι_π_ne _ h, (Φ ⋙ forget F).map_zero]
  have hip : i' ≫ p' = 𝟙 _ := by
    calc i' ≫ p' = ∑ m, (r.i ≫ (forget F).map (α.map (eX.hom ≫ b.π m)) ≫ a m ≫ a' m) ≫
          (forget F).map (α.map (b.ι m ≫ eX.inv)) ≫ r.r := by
          simp only [i', p', Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m]
          · rw [← Category.assoc ((Φ ⋙ forget F).map (biproduct.ι c m)), h1 m, Category.id_comp]
          · intro m' _ hm'
            rw [← Category.assoc ((Φ ⋙ forget F).map (biproduct.ι c m')), h2 m' m hm', zero_comp,
              comp_zero, comp_zero, comp_zero]
          · intro hm
            exact absurd (Finset.mem_univ m) hm
      _ = ∑ m, r.i ≫ (forget F).map (α.map (eX.hom ≫ (b.π m ≫ b.ι m) ≫ eX.inv)) ≫ r.r := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [ha m]
          simp only [Category.assoc, Functor.map_comp]
      _ = r.i ≫ (forget F).map (α.map (eX.hom ≫ (∑ m, b.π m ≫ b.ι m) ≫ eX.inv)) ≫ r.r := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Functor.map_sum]
      _ = 𝟙 _ := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id, α.map_id, (forget F).map_id,
            Category.id_comp, r.retract]
  obtain ⟨ε, hε⟩ := (Φ ⋙ forget F).map_surjective (p' ≫ i')
  have hε2 : ε ≫ ε = ε := (Φ ⋙ forget F).map_injective (by
    rw [(Φ ⋙ forget F).map_comp, hε, Category.assoc, ← Category.assoc i', hip,
      Category.id_comp])
  obtain ⟨c', s, q, hsq, hqs⟩ := IsIdempotentComplete.idempotents_split (⨁ c) ε hε2
  let iso : (forget F).obj Y ≅ (forget F).obj (Φ.obj c') :=
    { hom := i' ≫ (Φ ⋙ forget F).map q
      inv := (Φ ⋙ forget F).map s ≫ p'
      hom_inv_id := by
        rw [Category.assoc, ← (Φ ⋙ forget F).map_comp_assoc, hqs, hε, Category.assoc, hip,
          Category.comp_id, hip]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc p', ← hε, ← (Φ ⋙ forget F).map_comp,
          ← (Φ ⋙ forget F).map_comp, ← hqs, Category.assoc, hsq, Category.comp_id, hsq,
          (Φ ⋙ forget F).map_id]
        rfl }
  obtain ⟨φ, -⟩ := exists_iso_of_centralizer_essImage α hdom hY (hΦ c') iso
  exact ⟨c', ⟨φ⟩⟩

end DrinfeldCenter

end TensorCat
