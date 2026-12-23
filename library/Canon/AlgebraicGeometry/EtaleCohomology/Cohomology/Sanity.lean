import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage.Sanity
import Canon.Lemmas.ComplementaryLemmas.EtaleSupport
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Tests for sheaves with support in dimension at most `d`

The direct image of a sheaf on a closed subscheme of dimension at most `d` has support in dimension
at most `d`, and so has every sheaf on a scheme of dimension at most `d`.  Conversely the stalks of
a sheaf with support in dimension at most `d` are zero at the points whose closure has a larger
dimension.  So the constant sheaf `ℤ/2` on `Spec ℤ` has support in dimension at most `1`, not `0`.

On a curve with two components that meet, the constant sheaf `ℤ/2` is no union of direct images from
irreducible closed subschemes.
-/

section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.SupportInDimSanity

open ComplementaryLemmas.EtaleSupport

variable {X : Scheme.{u}}

/-- A sheaf isomorphic to the direct image of a sheaf on a closed subscheme of dimension at most `d`
has support in dimension at most `d`. -/
theorem isSupportedInDimLE_of_iso {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {d : ℕ}
    (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
    (e : (sheafToPresheaf _ _ ⋙ i.etaleDirectImage AddCommGrpCat.{u} ⋙
      presheafToSheaf _ _).obj G ≅ F) : IsSupportedInDimLE F d :=
  ⟨PUnit, fun _ => Z, fun _ => i, fun _ => G, fun _ => e.hom,
    fun _ => ⟨inferInstance, hd, inferInstance⟩, fun U s => ⟨⊤, GrothendieckTopology.top_mem _ _,
      fun V f _ => ⟨⟨⟩, e.inv.hom.app (op V) (F.obj.map f.op s), by
        have h := congrArg (fun k : F ⟶ F => k.hom.app (op V)) e.inv_hom_id
        exact ConcreteCategory.congr_hom h (F.obj.map f.op s)⟩⟩⟩

/-- On a scheme of dimension at most `d` every sheaf has support in dimension at most `d`. -/
theorem isSupportedInDimLE_of_topologicalKrullDim_le {d : ℕ}
    (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : IsSupportedInDimLE F d := by
  obtain ⟨e⟩ := nonempty_etaleDirectImage_id_iso (X := X) AddCommGrpCat.{u}
  exact isSupportedInDimLE_of_iso (𝟙 X) hd F ((presheafToSheaf _ _).mapIso (e.app F.obj) ≪≫
    asIso ((sheafificationAdjunction _ _).counit.app F))

/-- If a sheaf with support in dimension at most `d` has a nonzero stalk at a geometric point, the
closure of the image of that point has dimension at most `d`. -/
theorem topologicalKrullDim_closure_le {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {d : ℕ}
    (h : IsSupportedInDimLE F d) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (g : ((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj F) (hg : g ≠ 0) :
    topologicalKrullDim (closure {s default}) ≤ (d : WithBot ℕ∞) := by
  obtain ⟨ι, Z, i, G, c, hc, h⟩ := h
  obtain ⟨U, u, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective g
  obtain ⟨S, hS, h⟩ := h U t
  obtain ⟨V, f, hf, v, rfl⟩ := (pointSmallEtale s).jointly_surjective S hS u
  obtain ⟨k, t', ht'⟩ := h f hf
  have : IsClosedImmersion (i k) := (hc k).1
  have hs : s default ∈ Set.range (i k) := by
    by_contra hs
    have h₁ := ((pointSmallEtale s).toPresheafFiber_w_apply f v F.obj t).symm.trans
      (congrArg _ ht'.symm)
    have h₂ := (pointSmallEtale s).toPresheafFiber_naturality_apply (c k).hom V v t'
    exact hg (h₁.trans (h₂.symm.trans
      ((congrArg _ (eq_zero_of_notMem_range s (i k) (G k) hs _)).trans (map_zero _))))
  have hle : closure {s default} ⊆ Set.range (i k) :=
    (i k).isClosedEmbedding.isClosed_range.closure_subset_iff.2 (Set.singleton_subset_iff.2 hs)
  refine ((Topology.IsEmbedding.inclusion hle).isInducing.topologicalKrullDim_le.trans ?_).trans
    (hc k).2.1
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (i k).isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph).ge

/-- The constant sheaf `ℤ/2`. -/
noncomputable abbrev two (X : Scheme.{0}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{0} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj (.of (ZMod 2))

/-- Every point lies under a geometric point. -/
theorem exists_geometricPoint (Y : Scheme.{u}) (z : Y) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (r : Spec (.of Ω) ⟶ Y), r default = z :=
  ⟨SeparableClosure (Y.residueField z), inferInstance, inferInstance,
    (SpecToEquivOfField (SeparableClosure (Y.residueField z)) _).2
      ⟨z, CommRingCat.ofHom (algebraMap (Y.residueField z) _)⟩, by simp [SpecToEquivOfField]⟩

/-- The constant sheaf `ℤ/2` has a nonzero stalk at every geometric point. -/
theorem exists_stalk_ne_zero {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) :
    ∃ g : ((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{0})).obj (two X), g ≠ 0 :=
  let T : X.Etale := Etale.mk (𝟙 X)
  let t : (pointSmallEtale s).fiber.obj T := Over.homMk s (Category.comp_id s)
  ⟨_, fun h => one_ne_zero
    ((germ_constantSection_eq_zero_iff s (.of (ZMod 2)) T t (1 : ZMod 2)).1 h)⟩

/-- The constant sheaf `ℤ/2` on `Spec ℤ` has support in dimension at most `1`, and not at most
`0`. -/
theorem isSupportedInDimLE_int : IsSupportedInDimLE (two (Spec (.of ℤ))) 1 ∧
    ¬ IsSupportedInDimLE (two (Spec (.of ℤ))) 0 := by
  have hd : topologicalKrullDim (PrimeSpectrum ℤ) = 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℤ).trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField)
  refine ⟨isSupportedInDimLE_of_topologicalKrullDim_le hd.le _, fun h => ?_⟩
  obtain ⟨Ω, _, _, s, hs⟩ := exists_geometricPoint (Spec (.of ℤ)) (⊥ : PrimeSpectrum ℤ)
  obtain ⟨g, hg⟩ := exists_stalk_ne_zero s
  have h₁ := topologicalKrullDim_closure_le h s g hg
  have h₂ : closure {s default} = Set.univ := by
    rw [hs]
    exact (PrimeSpectrum.closure_singleton (⊥ : PrimeSpectrum ℤ)).trans PrimeSpectrum.zeroLocus_bot
  rw [h₂] at h₁
  have h₃ : topologicalKrullDim (PrimeSpectrum ℤ) ≤ 0 := (IsHomeomorph.topologicalKrullDim_eq _
    (Homeomorph.Set.univ (PrimeSpectrum ℤ)).isHomeomorph).ge.trans h₁
  rw [hd] at h₃
  exact absurd h₃ (by decide)

/-- The constant sections of `ℤ/2` are restricted to constant sections. -/
theorem map_constantSection {X : Scheme.{0}} {U V : X.Etale} (f : V ⟶ U) (a : ZMod 2) :
    (two X).obj.map f.op (constantSection (.of (ZMod 2)) U a) =
      constantSection (.of (ZMod 2)) V a :=
  (NatTrans.naturality_apply (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj
    (AddCommGrpCat.of (ZMod 2)))) f.op a).symm

/-- If a point lies on two irreducible components, with the generic points `η₁` and `η₂`, the
constant sheaf `ℤ/2` is no union of direct images from irreducible closed subschemes. -/
theorem not_exists_irreducible {X : Scheme.{0}} {x η₁ η₂ : X} (h₁ : ∀ y : X, y ⤳ η₁ → y = η₁)
    (h₂ : ∀ y : X, y ⤳ η₂ → y = η₂) (hne : η₁ ≠ η₂) (hx₁ : η₁ ⤳ x) (hx₂ : η₂ ⤳ x) :
    ¬ ∃ (ι : Type) (Z : ι → Scheme.{0}) (i : ∀ k, Z k ⟶ X)
      (G : ∀ k, Sheaf (Z k).smallEtaleTopology AddCommGrpCat.{0})
      (c : ∀ k, (sheafToPresheaf _ _ ⋙ (i k).etaleDirectImage AddCommGrpCat.{0} ⋙
        presheafToSheaf _ _).obj (G k) ⟶ two X),
      (∀ k, IsClosedImmersion (i k) ∧ IsIntegral (Z k)) ∧
      ∀ (U : X.Etale) (s : (two X).obj.obj (op U)), ∃ S ∈ X.smallEtaleTopology U,
        ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f →
          ∃ k t, (c k).hom.app (op V) t = (two X).obj.map f.op s := by
  rintro ⟨ι, Z, i, G, c, hc, h⟩
  obtain ⟨Ω, _, _, s, rfl⟩ := exists_geometricPoint X x
  let T : X.Etale := Etale.mk (𝟙 X)
  obtain ⟨S, hS, h⟩ := h T (constantSection (.of (ZMod 2)) T (1 : ZMod 2))
  obtain ⟨V, f, hf, v, -⟩ := (pointSmallEtale s).jointly_surjective S hS
    (Over.homMk s (Category.comp_id s))
  obtain ⟨k, t, ht⟩ := h f hf
  rw [map_constantSection] at ht
  have : IsClosedImmersion (i k) := (hc k).1
  have : IsIntegral (Z k) := (hc k).2
  let VL : Scheme.{0} := V.left
  let q : VL ⟶ X := V.hom
  have : Etale q := V.prop
  let w : Spec (.of Ω) ⟶ VL := v.left
  have hw : q (w default) = s default := by
    rw [← show w ≫ q = s from Over.w v, Hom.comp_apply]
  have key : ∀ η : X, η ⤳ s default → (∀ y : X, y ⤳ η → y = η) →
      i k (genericPoint (Z k)) = η := by
    intro η hη hmin
    obtain ⟨z, -, rfl⟩ := Flat.generalizingMap q (show η ⤳ q (w default) by rwa [hw])
    obtain ⟨Ω', _, _, r, rfl⟩ := exists_geometricPoint VL z
    let y : (pointSmallEtale (r ≫ q)).fiber.obj V := Over.homMk r rfl
    have hr : (r ≫ q) default ∈ Set.range (i k) := by
      by_contra hr
      refine one_ne_zero ((germ_constantSection_eq_zero_iff (r ≫ q) (.of (ZMod 2)) V y
        (1 : ZMod 2)).1 ((congrArg _ ht.symm).trans ?_))
      refine ((pointSmallEtale (r ≫ q)).toPresheafFiber_naturality_apply
        (c k).hom V y t).symm.trans ?_
      exact (congrArg _ (eq_zero_of_notMem_range (r ≫ q) (i k) (G k) hr _)).trans (map_zero _)
    obtain ⟨z', hz'⟩ := hr
    refine hmin _ ?_
    have := (genericPoint_specializes z').map (i k).continuous
    rwa [hz', Hom.comp_apply] at this
  exact hne ((key η₁ hx₁ h₁).symm.trans (key η₂ hx₂ h₂))

/-- The ring of the pairs of integers of one parity.  Its spectrum consists of two copies of
`Spec ℤ` that meet at the prime `2`. -/
def parity : Subring (ℤ × ℤ) :=
  RingHom.eqLocus ((Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ))
    ((Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ))

/-- The two copies of `Spec ℤ` have dimension at most `1`. -/
theorem topologicalKrullDim_parity_le : topologicalKrullDim (PrimeSpectrum parity) ≤ 1 := by
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  have : Algebra.IsIntegral ℤ parity := ⟨fun x =>
    (isIntegral_algHom_iff parity.subtype.toIntAlgHom Subtype.val_injective).1
      (Algebra.IsIntegral.isIntegral _)⟩
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap ℤ parity)) fun p q h =>
    Ideal.IsIntegral.comap_lt_comap h

/-- On the two copies of `Spec ℤ` that meet at the prime `2` the constant sheaf `ℤ/2` has support in
dimension at most `1`, but it is no union of direct images from irreducible closed subschemes. -/
theorem isSupportedInDimLE_parity : IsSupportedInDimLE (two (Spec (.of parity))) 1 ∧
    ¬ ∃ (ι : Type) (Z : ι → Scheme.{0}) (i : ∀ k, Z k ⟶ Spec (.of parity))
      (G : ∀ k, Sheaf (Z k).smallEtaleTopology AddCommGrpCat.{0})
      (c : ∀ k, (sheafToPresheaf _ _ ⋙ (i k).etaleDirectImage AddCommGrpCat.{0} ⋙
        presheafToSheaf _ _).obj (G k) ⟶ two (Spec (.of parity))),
      (∀ k, IsClosedImmersion (i k) ∧ IsIntegral (Z k)) ∧
      ∀ (U : (Spec (.of parity)).Etale) (s : (two (Spec (.of parity))).obj.obj (op U)),
        ∃ S ∈ (Spec (.of parity)).smallEtaleTopology U,
          ∀ ⦃V : (Spec (.of parity)).Etale⦄ (f : V ⟶ U), S f →
            ∃ k t, (c k).hom.app (op V) t = (two (Spec (.of parity))).obj.map f.op s := by
  let p₁ : PrimeSpectrum parity :=
    ⟨RingHom.ker ((RingHom.fst ℤ ℤ).comp parity.subtype), RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum parity :=
    ⟨RingHom.ker ((RingHom.snd ℤ ℤ).comp parity.subtype), RingHom.ker_isPrime _⟩
  let m : PrimeSpectrum parity := ⟨RingHom.ker (((Int.castRingHom (ZMod 2)).comp
    (RingHom.fst ℤ ℤ)).comp parity.subtype), RingHom.ker_isPrime _⟩
  let e₁ : parity := ⟨(2, 0), by change ((2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2); decide⟩
  let e₂ : parity := ⟨(0, 2), by change ((0 : ℤ) : ZMod 2) = ((2 : ℤ) : ZMod 2); decide⟩
  have min₁ (y : PrimeSpectrum parity) (hy : y ≤ p₁) : y = p₁ := by
    refine le_antisymm hy fun r (hr : r.1.1 = 0) => ?_
    have h : e₁ * r = 0 := Subtype.ext (Prod.ext (by change 2 * r.1.1 = 0; rw [hr]; rfl)
      (zero_mul r.1.2))
    exact (y.2.mem_or_mem (h ▸ y.1.zero_mem : e₁ * r ∈ y.1)).resolve_left fun h =>
      two_ne_zero (α := ℤ) (hy h)
  have min₂ (y : PrimeSpectrum parity) (hy : y ≤ p₂) : y = p₂ := by
    refine le_antisymm hy fun r (hr : r.1.2 = 0) => ?_
    have h : e₂ * r = 0 := Subtype.ext (Prod.ext (zero_mul r.1.1)
      (by change 2 * r.1.2 = 0; rw [hr]; rfl))
    exact (y.2.mem_or_mem (h ▸ y.1.zero_mem : e₂ * r ∈ y.1)).resolve_left fun h =>
      two_ne_zero (α := ℤ) (hy h)
  refine ⟨isSupportedInDimLE_of_topologicalKrullDim_le topologicalKrullDim_parity_le _,
    not_exists_irreducible (x := m) (η₁ := p₁) (η₂ := p₂)
      (fun y hy => min₁ y ((PrimeSpectrum.le_iff_specializes y p₁).2 hy))
      (fun y hy => min₂ y ((PrimeSpectrum.le_iff_specializes y p₂).2 hy)) (fun h => ?_)
      ((PrimeSpectrum.le_iff_specializes p₁ m).1 fun r (hr : r.1.1 = 0) => ?_)
      ((PrimeSpectrum.le_iff_specializes p₂ m).1 fun r (hr : r.1.2 = 0) => ?_)⟩
  · have h₁ : e₂ ∈ p₁.1 := (rfl : (0 : ℤ) = 0)
    have h₂ : e₂ ∈ p₂.1 := congrArg PrimeSpectrum.asIdeal h ▸ h₁
    exact two_ne_zero (α := ℤ) h₂
  · change ((r.1.1 : ℤ) : ZMod 2) = 0
    rw [hr]; rfl
  · have h : ((r.1.1 : ℤ) : ZMod 2) = ((r.1.2 : ℤ) : ZMod 2) := r.2
    change ((r.1.1 : ℤ) : ZMod 2) = 0
    rw [h, hr]; rfl

end AlgebraicGeometry.Scheme.SupportInDimSanity

end
