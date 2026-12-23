import Canon.Lemmas.Homology.ConeFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The Koszul complex of commuting endomorphisms

For commuting endomorphisms `f₀, …, f_{n-1}` of a cochain complex `L` in an additive category, the
Koszul complex is the mapping cone of `f₀` with the endomorphisms induced by the others, taken
iteratively. For `L` in degree `0` it lives in degrees `-n` to `0`, so that the top term is in
degree `0`. For derivations acting on a module with a flat connection this is its de Rham complex
with the top forms in degree `0`.

## Main results

* `CochainComplex.iteratedCone`: the iterated cone.
* `CochainComplex.iteratedConeMap`: the map induced by an equivariant map.
* `CochainComplex.iteratedConeAug`: the map induced by a map killing all the endomorphisms.
* `CochainComplex.quasiIso_iteratedConeMap`: an equivariant quasi-isomorphism induces one.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The endomorphism of the cone of `f` induced by an endomorphism commuting with `f`. -/
def coneEndo {L : CochainComplex C ℤ} (f g : L ⟶ L) (h : f ≫ g = g ≫ f) :
    mappingCone f ⟶ mappingCone f :=
  mappingCone.map f f g g h

/-- Commuting endomorphisms induce commuting endomorphisms of a cone. -/
theorem coneEndo_comm {L : CochainComplex C ℤ} (f g g' : L ⟶ L) (hg : f ≫ g = g ≫ f)
    (hg' : f ≫ g' = g' ≫ f) (h : g ≫ g' = g' ≫ g) :
    coneEndo f g hg ≫ coneEndo f g' hg' = coneEndo f g' hg' ≫ coneEndo f g hg := by
  rw [coneEndo, coneEndo, ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [h]

/-- The iterated cone (Koszul complex) of finitely many commuting endomorphisms of a complex. -/
def iteratedCone : ∀ (n : ℕ) (L : CochainComplex C ℤ) (f : Fin n → (L ⟶ L)),
    (∀ i j, f i ≫ f j = f j ≫ f i) → CochainComplex C ℤ
  | 0, L, _, _ => L
  | n + 1, _, f, h => iteratedCone n (mappingCone (f 0))
      (fun i => coneEndo (f 0) (f i.succ) (h _ _)) fun _ _ => coneEndo_comm _ _ _ _ _ (h _ _)

/-- The map of iterated cones induced by an equivariant map of complexes. -/
def iteratedConeMap : ∀ (n : ℕ) {L L' : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (f' : Fin n → (L' ⟶ L')) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (a : L ⟶ L'),
    (∀ i, f i ≫ a = a ≫ f' i) → (iteratedCone n L f h ⟶ iteratedCone n L' f' h')
  | 0, _, _, _, _, _, _, a, _ => a
  | n + 1, _, _, f, f', _, _, a, ha => iteratedConeMap n _ _ _ _
      (mappingCone.map (f 0) (f' 0) a a (ha 0)) fun i => by
        simp only [coneEndo, ← mappingCone.map_comp, ha]

/-- The identity induces the identity of the iterated cone. -/
theorem iteratedConeMap_id : ∀ (n : ℕ) {L : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i),
    iteratedConeMap n f f h h (𝟙 L) (fun _ => by simp) = 𝟙 _
  | 0, _, _, _ => rfl
  | n + 1, _, f, h => by
    simp only [iteratedConeMap, mappingCone.map_id]
    exact iteratedConeMap_id n _ _

/-- The map of iterated cones respects composition. -/
theorem iteratedConeMap_comp : ∀ (n : ℕ) {L L' L'' : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (f' : Fin n → (L' ⟶ L')) (f'' : Fin n → (L'' ⟶ L'')) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (h'' : ∀ i j, f'' i ≫ f'' j = f'' j ≫ f'' i)
    (a : L ⟶ L') (b : L' ⟶ L'') (ha : ∀ i, f i ≫ a = a ≫ f' i)
    (hb : ∀ i, f' i ≫ b = b ≫ f'' i),
    iteratedConeMap n f f'' h h'' (a ≫ b) (fun i => by rw [reassoc_of% ha i, hb i, Category.assoc])
      = iteratedConeMap n f f' h h' a ha ≫ iteratedConeMap n f' f'' h' h'' b hb
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, f, f', f'', h, h', h'', a, b, ha, hb => by
    simp only [iteratedConeMap]
    refine Eq.trans ?_ (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _)
    congr 1
    exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- An equivariant isomorphism induces an isomorphism of iterated cones. -/
@[simps]
def iteratedConeIso (n : ℕ) {L L' : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (f' : Fin n → (L' ⟶ L')) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (a : L ≅ L')
    (ha : ∀ i, f i ≫ a.hom = a.hom ≫ f' i) :
    iteratedCone n L f h ≅ iteratedCone n L' f' h' where
  hom := iteratedConeMap n f f' h h' a.hom ha
  inv := iteratedConeMap n f' f h' h a.inv fun i => by
    rw [← cancel_epi a.hom, ← reassoc_of% ha i, a.hom_inv_id, Category.comp_id,
      a.hom_inv_id_assoc]
  hom_inv_id := by
    rw [← iteratedConeMap_comp n]
    simp only [a.hom_inv_id, iteratedConeMap_id]
  inv_hom_id := by
    rw [← iteratedConeMap_comp n]
    simp only [a.inv_hom_id, iteratedConeMap_id]

end Preadditive

variable [Abelian C]

/-- The map out of an iterated cone induced by a map killing all the endomorphisms. -/
def iteratedConeAug : ∀ (n : ℕ) {L M : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : L ⟶ M),
    (∀ i, f i ≫ a = 0) → (iteratedCone n L f h ⟶ M)
  | 0, _, _, _, _, a, _ => a
  | n + 1, _, _, f, h, a, ha => iteratedConeAug n _ _
      (mappingCone.descShortComplex (ShortComplex.mk (f 0) a (ha 0))) fun i => by
        have e : coneEndo (f 0) (f i.succ) (h _ _) ≫
            mappingCone.descShortComplex (ShortComplex.mk (f 0) a (ha 0)) =
            mappingCone.descShortComplex (ShortComplex.mk (f 0) a (ha 0)) ≫ 0 :=
          mappingCone.map_descShortComplex (ShortComplex.mk (f 0) a (ha 0))
            (ShortComplex.mk (f 0) a (ha 0))
            { τ₁ := f i.succ, τ₂ := f i.succ, τ₃ := 0, comm₁₂ := (h _ _).symm
              comm₂₃ := by simp [ha] }
        exact e.trans comp_zero

/-- Equal maps induce equal maps out of an iterated cone. -/
theorem iteratedConeAug_congr (n : ℕ) {L M : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) {a a' : L ⟶ M} {ha : ∀ i, f i ≫ a = 0}
    {ha' : ∀ i, f i ≫ a' = 0} (e : a = a') :
    iteratedConeAug n f h a ha = iteratedConeAug n f h a' ha' := by
  subst e
  rfl

/-- The map out of a cone induced by `g` followed by `t` is that induced by `g ≫ t`. -/
theorem descShortComplex_comp (S : ShortComplex (CochainComplex C ℤ)) {T : CochainComplex C ℤ}
    (t : S.X₃ ⟶ T) :
    mappingCone.descShortComplex S ≫ t =
      mappingCone.descShortComplex (ShortComplex.mk S.f (S.g ≫ t) (by simp)) := by
  have e := mappingCone.map_descShortComplex S (ShortComplex.mk S.f (S.g ≫ t) (by simp))
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := t }
  simpa only [mappingCone.map_id, Category.id_comp] using e.symm

/-- Equivariant maps are compatible with the maps out of iterated cones. -/
theorem iteratedConeMap_aug : ∀ (n : ℕ) {L L' M : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (f' : Fin n → (L' ⟶ L')) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (b : L ⟶ L') (hb : ∀ i, f i ≫ b = b ≫ f' i)
    (a : L' ⟶ M) (ha : ∀ i, f' i ≫ a = 0),
    iteratedConeMap n f f' h h' b hb ≫ iteratedConeAug n f' h' a ha =
      iteratedConeAug n f h (b ≫ a) (fun i => by rw [reassoc_of% hb i, ha i, comp_zero])
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, f, f', _, _, b, hb, a, ha => by
    refine (iteratedConeMap_aug n _ _ _ _ _ _ _ _).trans ?_
    have e := mappingCone.map_descShortComplex
      (ShortComplex.mk (f 0) (b ≫ a) (by rw [reassoc_of% hb 0, ha 0, comp_zero]))
      (ShortComplex.mk (f' 0) a (ha 0))
      { τ₁ := b, τ₂ := b, τ₃ := 𝟙 _, comm₁₂ := (hb 0).symm }
    simp only [Category.comp_id] at e
    simp only [e]
    rfl

/-- An equivariant quasi-isomorphism induces a quasi-isomorphism of iterated cones. -/
theorem quasiIso_iteratedConeMap : ∀ (n : ℕ) {L L' : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (f' : Fin n → (L' ⟶ L')) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (a : L ⟶ L') (ha : ∀ i, f i ≫ a = a ≫ f' i),
    QuasiIso a → QuasiIso (iteratedConeMap n f f' h h' a ha)
  | 0, _, _, _, _, _, _, _, _, hq => hq
  | n + 1, _, _, f, f', _, _, a, ha, _ =>
    quasiIso_iteratedConeMap n _ _ _ _ _ _
      (DerivedCategory.quasiIso_mappingCone_map (f 0) (f' 0) a a (ha 0))

end CochainComplex

end
