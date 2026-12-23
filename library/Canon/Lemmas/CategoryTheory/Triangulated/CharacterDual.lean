import Canon.Lemmas.CategoryTheory.Triangulated.BrownRepresentability
import Mathlib.Algebra.Module.CharacterModule

/-!
# Character duals

The characters of the maps from an object `E` to other objects are represented by the character dual
of `E`, also called its Brown-Comenetz dual.  Compact objects of a compactly generated triangulated
category have character duals, and duals of cones are cones of duals.

## Main definition

* `CategoryTheory.Triangulated.IsCharacterDual`

## Main results

* `CategoryTheory.Triangulated.exists_isCharacterDual`: existence for compact objects.
* `CategoryTheory.Triangulated.IsCharacterDual.exists_cone`: duals of cones.
* `CategoryTheory.Triangulated.IsCharacterDual.comp_eq_zero`: maps that vanish on an open part.
-/

universe w v u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick Opposite

/-- Characters extend along homomorphisms that kill less. -/
theorem exists_character_comp {A B : Type*} [AddCommGroup A] [AddCommGroup B] (ψ : A →+ B)
    (φ : A →+ AddCircle (1 : ℚ)) (h : ∀ x, ψ x = 0 → φ x = 0) :
    ∃ χ : B →+ AddCircle (1 : ℚ), ∀ x, χ (ψ x) = φ x := by
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective (R := ℤ)
    (QuotientAddGroup.kerLift ψ).toIntLinearMap (QuotientAddGroup.kerLift_injective ψ)
    (QuotientAddGroup.lift ψ.ker φ h)
  exact ⟨χ, fun x => DFunLike.congr_fun hχ (x : A ⧸ ψ.ker)⟩

variable {C : Type*} [Category* C] [Preadditive C]

/-- The object `T` is the *character dual* of `E`, with universal character `ε`: every character of
the maps from `E` to an object comes from a unique map to `T`. -/
structure IsCharacterDual {E T : C} (ε : (E ⟶ T) →+ AddCircle (1 : ℚ)) : Prop where
  eq_zero {N : C} (m : N ⟶ T) (h : ∀ f : E ⟶ N, ε (f ≫ m) = 0) : m = 0
  exists_eq {N : C} (χ : (E ⟶ N) →+ AddCircle (1 : ℚ)) : ∃ m : N ⟶ T, ∀ f, ε (f ≫ m) = χ f

variable {E E₀ T T₀ : C} {ε : (E ⟶ T) →+ AddCircle (1 : ℚ)} {ε₀ : (E₀ ⟶ T₀) →+ AddCircle (1 : ℚ)}
  {a : E₀ ⟶ E} {α : T₀ ⟶ T}

theorem IsCharacterDual.hom_ext (h : IsCharacterDual ε) {N : C} {m n : N ⟶ T}
    (hmn : ∀ f : E ⟶ N, ε (f ≫ m) = ε (f ≫ n)) : m = n :=
  sub_eq_zero.1 (h.eq_zero _ fun f => by rw [Preadditive.comp_sub, map_sub, hmn, sub_self])

/-- Isomorphic objects have the same dual. -/
theorem IsCharacterDual.of_iso (h : IsCharacterDual ε) (i : E ≅ E₀) :
    IsCharacterDual (ε.comp (Preadditive.leftComp T i.hom)) where
  eq_zero m hm := h.eq_zero m fun f => by
    rw [← hm (i.inv ≫ f), assoc]
    exact congrArg ε (i.hom_inv_id_assoc _).symm
  exists_eq {N} χ := by
    obtain ⟨m, hm⟩ := h.exists_eq (χ.comp (Preadditive.leftComp N i.inv))
    refine ⟨m, fun f => ?_⟩
    have h1 : ε ((i.hom ≫ f) ≫ m) = χ (i.inv ≫ i.hom ≫ f) := hm _
    rwa [i.inv_hom_id_assoc, assoc] at h1

/-- Maps have duals. -/
theorem IsCharacterDual.exists_map (h : IsCharacterDual ε) (ε₀ : (E₀ ⟶ T₀) →+ AddCircle (1 : ℚ))
    (a : E₀ ⟶ E) : ∃ α : T₀ ⟶ T, ∀ f : E ⟶ T₀, ε (f ≫ α) = ε₀ (a ≫ f) :=
  h.exists_eq (ε₀.comp (Preadditive.leftComp T₀ a))

/-- **Maps that vanish on an open part.** Let the functor `j` be the restriction to an open part.
Let `E₀` be supported there, let `K ⟶ X` split there, and let `E₀ ⟶ E ⟶ N` factor through `X`. If
all maps from `X` to the dual of `E₀` which vanish in the dual of `E` are zero there, and if no map
from the rest of `E` to `N` is left, then `E ⟶ N` vanishes modulo `K`. -/
theorem IsCharacterDual.comp_eq_zero {D : Type*} [Category* D] [Preadditive D] (j : C ⥤ D)
    [j.Additive] (h₀ : IsCharacterDual ε₀) (h : IsCharacterDual ε)
    (hα : ∀ f : E ⟶ T₀, ε (f ≫ α) = ε₀ (a ≫ f))
    (hE : ∀ {Z : C} (f : E₀ ⟶ Z), j.map f = 0 → f = 0) {K X N Y : C} {κ : K ⟶ X} {ξ : X ⟶ N}
    {p : N ⟶ Y} (hp : κ ≫ ξ ≫ p = 0) (hN : ∀ f : E ⟶ N, a ≫ f = 0 → f = 0)
    (hX : ∀ u : j.obj X ⟶ j.obj T₀, u ≫ j.map α = 0 → u = 0) {s : j.obj X ⟶ j.obj K}
    (hs : s ≫ j.map κ = 𝟙 _) {f : E ⟶ N} {f₀ : E₀ ⟶ X} (hf : a ≫ f = f₀ ≫ ξ) : f ≫ p = 0 := by
  refine CharacterModule.eq_zero_of_character_apply fun φ => ?_
  obtain ⟨μ, hμ⟩ := h.exists_eq φ
  -- the character of the maps to `N` comes from the maps from `E₀`
  obtain ⟨ψ, hψ⟩ := exists_character_comp (Preadditive.leftComp N a)
    (ε.comp (Preadditive.rightComp E (p ≫ μ))) fun g hg => by
      rw [hN g hg, map_zero]
  obtain ⟨m, hm⟩ := h₀.exists_eq ψ
  have h1 : m ≫ α = p ≫ μ := h.hom_ext fun g => by
    rw [← assoc, hα, ← assoc, hm]
    exact hψ g
  -- it vanishes on `X`
  have h2 : j.map ξ ≫ j.map p = 0 := by
    rw [← id_comp (j.map ξ), ← hs, assoc, assoc, ← j.map_comp, ← j.map_comp, hp, j.map_zero,
      comp_zero]
  have h3 : j.map (ξ ≫ m) = 0 := hX _ (by
    rw [← j.map_comp, assoc, h1, j.map_comp, j.map_comp, reassoc_of% h2, zero_comp])
  have h4 : f₀ ≫ ξ ≫ m = 0 := hE _ (by rw [j.map_comp, h3, comp_zero])
  refine (hμ (f ≫ p)).symm.trans ?_
  rw [assoc, ← h1, ← assoc, hα, ← assoc, hf, assoc, h4, map_zero]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Shifts of an object have shifts of its dual. -/
theorem IsCharacterDual.exists_shift (h : IsCharacterDual ε) (n : ℤ) :
    ∃ ε' : (E⟦n⟧ ⟶ T⟦n⟧) →+ AddCircle (1 : ℚ), IsCharacterDual ε' ∧ ∀ f, ε' (f⟦n⟧' ) = ε f := by
  let F := shiftFunctor C n
  let u : (E ⟶ T) ≃+ (E⟦n⟧ ⟶ T⟦n⟧) :=
    AddEquiv.ofBijective F.mapAddHom ⟨F.map_injective, F.map_surjective⟩
  have hu (f : E ⟶ T) : u.symm (f⟦n⟧' ) = f := u.symm_apply_apply f
  have key {N : C} (f : E ⟶ N⟦-n⟧) (m : N⟦-n⟧ ⟶ T) :
      ε (u.symm ((f⟦n⟧' ≫ (shiftNegShift N n).hom) ≫ (shiftNegShift N n).inv ≫ m⟦n⟧' )) =
        ε (f ≫ m) := by
    rw [assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
    exact congrArg ε (hu _)
  refine ⟨ε.comp u.symm.toAddMonoidHom, ⟨fun {N} m hm => ?_, fun {N} χ => ?_⟩,
    fun f => congrArg ε (hu f)⟩
  · let i := shiftNegShift N n
    obtain ⟨m', h₁⟩ := F.map_surjective (i.hom ≫ m)
    obtain rfl : i.inv ≫ F.map m' = m := by rw [h₁, Iso.inv_hom_id_assoc]
    rw [h.eq_zero m' fun f => (key f m').symm.trans (hm _), F.map_zero, comp_zero]
  · let i := shiftNegShift N n
    obtain ⟨m, hm⟩ := h.exists_eq (χ.comp ((Preadditive.rightComp _ i.hom).comp F.mapAddHom))
    refine ⟨i.inv ≫ F.map m, fun f => ?_⟩
    obtain ⟨f', hf⟩ := F.map_surjective (f ≫ i.inv)
    obtain rfl : F.map f' ≫ i.hom = f := by rw [hf, assoc, Iso.inv_hom_id, comp_id]
    exact (key f' m).trans (hm f')

variable [HasZeroObject C] [Pretriangulated C] {E₁ T₁ : C} {b : E ⟶ E₁} {d : E₁ ⟶ E₀⟦(1 : ℤ)⟧}
  {β : T ⟶ T₁} {γ : T₁ ⟶ T₀⟦(1 : ℤ)⟧}

/-- **Duals of cones** are cones of duals. -/
theorem IsCharacterDual.exists_cone (h₀ : IsCharacterDual ε₀) (h : IsCharacterDual ε)
    (hα : ∀ f : E ⟶ T₀, ε (f ≫ α) = ε₀ (a ≫ f)) (hE : Triangle.mk a b d ∈ distTriang C)
    (hT : Triangle.mk α β γ ∈ distTriang C) :
    ∃ ε₁ : (E₁ ⟶ T₁) →+ AddCircle (1 : ℚ), IsCharacterDual ε₁ := by
  obtain ⟨ε₀', h₀', hε₀⟩ := h₀.exists_shift 1
  obtain ⟨ε', h', hε⟩ := h.exists_shift 1
  have hα' (f : E⟦(1 : ℤ)⟧ ⟶ T₀⟦(1 : ℤ)⟧) : ε' (f ≫ α⟦1⟧' ) = ε₀' (a⟦1⟧' ≫ f) := by
    obtain ⟨f, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective f
    rw [← Functor.map_comp, ← Functor.map_comp, hε, hε₀, hα]
  -- the character of the maps between the cones
  let ψ : (E₁ ⟶ T) × (E₀⟦(1 : ℤ)⟧ ⟶ T₁) →+ (E₁ ⟶ T₁) :=
    (Preadditive.rightComp E₁ β).coprod (Preadditive.leftComp T₁ d)
  let φ : (E₁ ⟶ T) × (E₀⟦(1 : ℤ)⟧ ⟶ T₁) →+ AddCircle (1 : ℚ) :=
    (ε.comp (Preadditive.leftComp T b)).coprod (-ε₀'.comp (Preadditive.rightComp _ γ))
  obtain ⟨ε₁, hε₁⟩ := exists_character_comp ψ φ fun ⟨x, y⟩ hxy => by
    have h1 : x ≫ β + d ≫ y = 0 := hxy
    obtain ⟨w, hw, hw'⟩ : ∃ w : E ⟶ T₀, b ≫ x = w ≫ α ∧
        (-a⟦(1 : ℤ)⟧' ) ≫ w⟦(1 : ℤ)⟧' = (-y) ≫ γ :=
      complete_distinguished_triangle_morphism₁ _ _ (rot_of_distTriang _ hE) hT x (-y) (by
        show d ≫ (-y) = x ≫ β
        rw [Preadditive.comp_neg, neg_eq_iff_add_eq_zero, add_comm, h1])
    show ε (b ≫ x) + -ε₀' (y ≫ γ) = 0
    rw [Preadditive.neg_comp, Preadditive.neg_comp, neg_inj] at hw'
    rw [hw, hα, ← hε₀, Functor.map_comp, hw', add_neg_cancel]
  have hβ (x : E₁ ⟶ T) : ε₁ (x ≫ β) = ε (b ≫ x) := by
    have h1 : ε₁ (x ≫ β + d ≫ 0) = ε (b ≫ x) + -ε₀' (0 ≫ γ) := hε₁ (x, 0)
    rwa [comp_zero, zero_comp, map_zero, neg_zero, add_zero, add_zero] at h1
  have hd (y : E₀⟦(1 : ℤ)⟧ ⟶ T₁) : ε₁ (d ≫ y) = -ε₀' (y ≫ γ) := by
    have h1 : ε₁ (0 ≫ β + d ≫ y) = ε (b ≫ 0) + -ε₀' (y ≫ γ) := hε₁ (0, y)
    rwa [comp_zero, zero_comp, map_zero, zero_add, zero_add] at h1
  refine ⟨ε₁, fun {N} m hm => ?_, fun {N} χ => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n : N ⟶ T, m = n ≫ β := Triangle.coyoneda_exact₃ _ hT m
      (h₀'.eq_zero _ fun f => by
        show ε₀' (f ≫ m ≫ γ) = 0
        rw [← assoc, ← neg_eq_zero, ← hd, ← assoc, hm])
    obtain ⟨χ, hχ⟩ := exists_character_comp (Preadditive.leftComp N a)
      (ε.comp (Preadditive.rightComp E n)) fun f hf => by
        obtain ⟨g, rfl⟩ : ∃ g : E₁ ⟶ N, f = b ≫ g := Triangle.yoneda_exact₂ _ hE f hf
        show ε ((b ≫ g) ≫ n) = 0
        rw [assoc, ← hβ, assoc, hm]
    obtain ⟨l, hl⟩ := h₀.exists_eq χ
    have hn : l ≫ α = n := h.hom_ext fun f => by
      rw [← assoc, hα, ← assoc, hl]
      exact hχ f
    have h1 : α ≫ β = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← hn, assoc, h1, comp_zero]
  · obtain ⟨q, hq⟩ := h₀'.exists_eq (-χ.comp (Preadditive.leftComp N d))
    obtain ⟨m, rfl⟩ : ∃ m : N ⟶ T₁, q = m ≫ γ := Triangle.coyoneda_exact₁ _ hT q
      (h'.eq_zero _ fun f => by
        have h1 : d ≫ a⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hE
        show ε' (f ≫ q ≫ α⟦(1 : ℤ)⟧' ) = 0
        rw [← assoc, hα', ← assoc, hq]
        show -χ (d ≫ _) = 0
        rw [reassoc_of% h1, zero_comp, map_zero, neg_zero])
    obtain ⟨χ', hχ'⟩ := exists_character_comp (Preadditive.leftComp N b)
      (χ - ε₁.comp (Preadditive.rightComp E₁ m)) fun f hf => by
        obtain ⟨g, rfl⟩ : ∃ g : E₀⟦(1 : ℤ)⟧ ⟶ N, f = d ≫ g := Triangle.yoneda_exact₃ _ hE f hf
        have h1 : ε₀' (g ≫ m ≫ γ) = -χ (d ≫ g) := hq g
        show χ (d ≫ g) - ε₁ ((d ≫ g) ≫ m) = 0
        rw [assoc, hd, assoc, h1, neg_neg, sub_self]
    obtain ⟨n, hn⟩ := h.exists_eq χ'
    refine ⟨m + n ≫ β, fun f => ?_⟩
    have h1 : χ' (b ≫ f) = χ f - ε₁ (f ≫ m) := hχ' f
    rw [Preadditive.comp_add, map_add, ← assoc, hβ, ← assoc, hn, h1, add_sub_cancel]

section Existence

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The characters of the maps from an object to other objects. -/
def characters (E : C) : Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj X := .of ((E ⟶ X.unop) →+ AddCircle (1 : ℚ))
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom' (Preadditive.rightComp E f.unop))
  map_id X := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ : (E ⟶ X.unop) →+ _ =>
    AddMonoidHom.ext fun f => congrArg χ (comp_id f)
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ =>
    AddMonoidHom.ext fun h => congrArg (show _ →+ AddCircle (1 : ℚ) from χ)
      (assoc h g.unop f.unop).symm

instance (E : C) : (characters E).Additive where
  map_add {X _ f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ : (E ⟶ X.unop) →+ _ =>
    AddMonoidHom.ext fun h => (congrArg χ (Preadditive.comp_add _ _ _ h f.unop g.unop)).trans
      (map_add χ _ _)

/-- Characters of the maps from a compact object send coproducts to products. -/
theorem sendsCoproducts_characters {E : C} (hE : factorsFiniteSums.{w} C E) :
    SendsCoproducts.{w} (characters E) := fun J Y _ => by
  refine ⟨fun (x : (E ⟶ ∐ Y) →+ AddCircle (1 : ℚ)) (y : (E ⟶ ∐ Y) →+ AddCircle (1 : ℚ)) hxy =>
    AddMonoidHom.ext fun f => ?_, fun (x : ∀ j, (E ⟶ Y j) →+ AddCircle (1 : ℚ)) => ?_⟩
  · obtain ⟨s, hs⟩ := hE Y f
    rw [← hs, sigmaRestrict, Preadditive.comp_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← assoc]
    exact DFunLike.congr_fun (show x.comp (Preadditive.rightComp E (Sigma.ι Y j)) =
      y.comp (Preadditive.rightComp E (Sigma.ι Y j)) from congrFun hxy j) (f ≫ sigmaProj Y j)
  · have hfin (f : E ⟶ ∐ Y) : (Function.support fun j => x j (f ≫ sigmaProj Y j)).Finite := by
      obtain ⟨s, hs⟩ := hE Y f
      refine s.finite_toSet.subset fun j hj => by_contra fun hjs => hj ?_
      have h1 : sigmaRestrict Y s ≫ sigmaProj Y j = 0 := by
        rw [sigmaRestrict, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [assoc, ι_sigmaProj_of_ne _ (ne_of_mem_of_not_mem hi hjs), comp_zero]
      show x j (f ≫ sigmaProj Y j) = 0
      rw [← hs, assoc, h1, comp_zero, map_zero]
    refine ⟨AddMonoidHom.mk' (fun f : E ⟶ ∐ Y => ∑ᶠ j, x j (f ≫ sigmaProj Y j)) fun f g => ?_,
      funext fun j => AddMonoidHom.ext fun f : E ⟶ Y j => ?_⟩
    · simp only [Preadditive.add_comp, map_add]
      exact finsum_add_distrib (hfin f) (hfin g)
    · show ∑ᶠ i, x i ((f ≫ Sigma.ι Y j) ≫ sigmaProj Y i) = x j f
      rw [finsum_eq_single _ j fun i hi => by
        rw [assoc, ι_sigmaProj_of_ne _ hi.symm, comp_zero, map_zero], assoc, ι_sigmaProj_self,
        comp_id]

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

theorem isCohomological_characters (E : C) : IsCohomological (characters E) :=
  fun T hT (x : (E ⟶ T.obj₂) →+ AddCircle (1 : ℚ)) hx => by
    obtain ⟨y, hy⟩ := exists_character_comp (Preadditive.rightComp E T.mor₂) x fun f hf => by
      obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f hf
      exact DFunLike.congr_fun (show x.comp (Preadditive.rightComp E T.mor₁) = 0 from hx) g
    exact ⟨y, AddMonoidHom.ext hy⟩

/-- **Character duals exist** for compact objects of compactly generated categories. -/
theorem exists_isCharacterDual [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]
    {ι : Type w} (G : ι → C) (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) {E : C}
    (hE : factorsFiniteSums.{w} C E) :
    ∃ (T : C) (ε : (E ⟶ T) →+ AddCircle (1 : ℚ)), IsCharacterDual ε := by
  have (i : ι) (n : ℤ) : Small.{w} ((characters E).obj (op ((G i)⟦n⟧))) := by
    have h : Function.Injective fun (χ : (E ⟶ (G i)⟦n⟧) →+ AddCircle (1 : ℚ)) f => χ f :=
      DFunLike.coe_injective
    exact small_of_injective h
  obtain ⟨T, ε : (E ⟶ T) →+ AddCircle (1 : ℚ), hε⟩ := exists_universalElement (K := characters E) G
    (isCohomological_characters E) (sendsCoproducts_characters hE) hG hdetect
  refine ⟨T, ε, ⟨fun {N} m hm => (hε N).1 (AddMonoidHom.ext fun f : E ⟶ N => ?_), fun {N} χ => ?_⟩⟩
  · show ε (f ≫ m) = ε (f ≫ 0)
    rw [hm, comp_zero, map_zero]
  · obtain ⟨m, hm⟩ := (hε N).2 χ
    exact ⟨m, fun f => DFunLike.congr_fun (show ε.comp (Preadditive.rightComp E m) = χ from hm) f⟩

end Existence

end CategoryTheory.Triangulated
