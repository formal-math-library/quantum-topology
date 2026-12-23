import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.MonoidalTransports
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.MultiVariableColimit
import Canon.Lemmas.InfinityCat.ReversedMonoidal
import Canon.Lemmas.SatakeTheory.QuasicategoryFacts.Proofs.Equivalences

/-!
# Colimits over products of contractible shapes

Let `L i` be weakly contractible shapes along which the tensor product of a symmetric monoidal
infinity-category preserves colimits in each variable.  Then a diagram on the product of the
`L i` whose `i`-th component depends only on the `i`-th index has as colimit the family of the
colimits of these components, and the functors associated to the maps of finite pointed sets
preserve this colimit.  The shapes need not be sifted: only one variable moves at a time.

See more: Lurie, *Higher algebra*, the proof of Proposition 3.1.3.3.

## Main results

* `InfinityCat.isColimitCylinder_piSSetProj`: a colimit pulled back to a product of shapes.
* `Canon.SymmetricMonoidalQuasicategory.preservesColimitOf_map_of_slots`: the strict form.
* `InfinityCat.SymmetricMonoidalInfinityCategory.preservesColimitOf_of_slots`: in the fibres.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.preservesColimitOf_product`:
  the presentable case; `exists_preservesColimitOf_product_of_isPullback` for its base changes,
  such as the underlying monoidal infinity-category.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace SSet

/-- A map that is equivalent to a constant one is equivalent to the constant
map at any of its values. -/
theorem AreEquivalentMaps.const_value {K X : SSet.{u}} {a : K ⟶ X} {y : X _⦋0⦌}
    (h : AreEquivalentMaps a (const y)) (v : K _⦋0⦌) :
    AreEquivalentMaps a (const (a.app _ v)) := by
  have := h.precomp (const (X := K) v)
  rw [const_comp, comp_const] at this
  exact h.trans this.symm

/-- Over a weakly contractible shape constant cylinders are colimit cylinders. -/
theorem isColimitCylinder_const_of_contractible {K X : SSet.{u}} [Quasicategory X]
    (hK : Canon.IsWeakEquivalence (toPt_o K)) (x : X _⦋0⦌) :
    IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x := by
  have hpt : IsColimitCylinder (const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x :=
    InfinityCat.isColimitCocone_iff_isColimitCylinder.1
      (InfinityCat.isColimitCocone_const_of_isTerminal stdSimplex.isTerminalObj₀ x)
  have h := ((isCofinal_toPt_of_isWeakEquivalence hK).isColimitCylinder_precomp_iff
    (comp_const _ _)).2 hpt
  rwa [comp_const] at h

end SSet

namespace InfinityCat

variable {ι : Type} [Finite ι] {L : ι → SSet.{u}} {U : SSet.{u}} [SSet.Quasicategory U]

/-- A colimit over one of the shapes, pulled back to their product, is a colimit, if constant
cylinders over the other shapes are colimits. -/
theorem isColimitCylinder_piSSetProj
    (hconst : ∀ i (x : U _⦋0⦌), IsColimitCylinder (SSet.const x : L i ⊗ Δ[1] ⟶ U) x)
    (i : ι) {k : L i ⊗ Δ[1] ⟶ U} {z : U _⦋0⦌} (hk : IsColimitCylinder k z) :
    IsColimitCylinder (piSSetProj i ▷ Δ[1] ≫ k) z := by
  classical
  let h : ∀ j, L j ⊗ Δ[1] ⟶ U :=
    fun j => if e : j = i then e ▸ k else SSet.const z
  have hi : h i = k := dif_pos rfl
  have hne : ∀ j, j ≠ i → h j = SSet.const z := fun j e => dif_neg e
  obtain ⟨H, eH, -⟩ := hk.exists_homotopy
  have hz : ∀ j, ι₁ ≫ h j = SSet.const z := fun j => by
    by_cases e : j = i
    · subst e
      rw [hi, ← eH]
      exact H.h₁
    · rw [hne j e, SSet.comp_const]
  have := isColimitCylinder_piCylinder_comp ι inferInstance L (fun _ => U) (piSSetProj i) h
    (fun _ => z) hz fun j x => ?_
  · rwa [piCylinder_proj, hi] at this
  by_cases e : j = i
  · subst e
    rw [piSSetInsert_proj_self, Category.comp_id, hi]
    exact hk
  · rw [piSSetInsert_proj_of_ne (X := fun _ => U) j x (Ne.symm e), SSet.comp_const,
      SSet.const_app_vertex_o]
    exact hconst j _

end InfinityCat

namespace Canon.SymmetricMonoidalQuasicategory

variable (C : SymmetricMonoidalQuasicategory.{u})

/-- The tensor product preserves colimits of the shape `J` in each variable. -/
def TensorKeepsColimitsInEachVariable (J : SSet.{u}) : Prop :=
  ∀ (X : C.underlying ⟶ C.diagram.obj (SegalGamma.mk 2)) (i : Fin 2) (y : C.underlying _⦋0⦌),
    AreEquivalentMaps (X ≫ C.projMap i) (𝟙 _) →
    (∀ j, j ≠ i → AreEquivalentMaps (X ≫ C.projMap j) (SSet.const y)) →
    ∀ (k : J ⊗ Δ[1] ⟶ C.underlying) (z : C.underlying _⦋0⦌), IsColimitCylinder k z →
      IsColimitCylinder (k ≫ X ≫ C.tensor) ((X ≫ C.tensor).app _ z)

section

variable {C} {J : SSet.{u}} (hne : Nonempty (J _⦋0⦌))
  (hconst : ∀ (m : ℕ) (x : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌),
    IsColimitCylinder (SSet.const x : J ⊗ Δ[1] ⟶ _) x)
  (hcol : ∀ a : J ⟶ C.underlying, ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
  (hT : C.TensorKeepsColimitsInEachVariable J)

include hne hconst hcol hT

omit hne in
/-- The tensor product preserves the colimit of a diagram of pairs one of which is constant. -/
theorem preservesColimitOf_tensor_of_slot (d : J ⟶ C.diagram.obj (SegalGamma.mk 2)) (j : Fin 2)
    {y : C.underlying _⦋0⦌} (hd : AreEquivalentMaps (d ≫ C.projMap j) (SSet.const y)) :
    PreservesColimitOf C.tensor d := by
  have := C.isQuasicategory
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, j ≠ i := by fin_cases j <;> simp
  have hother : ∀ q, q ≠ i → q = j := fun q hq => by omega
  obtain ⟨k, z, hk₀, hk⟩ := hcol (d ≫ C.projMap i)
  obtain ⟨H, eH, -⟩ := id hk.exists_homotopy
  have hk₁ : ι₁ ≫ k = SSet.const z := eH ▸ H.h₁
  obtain ⟨X, hX⟩ := C.exists_proj_equivalent (K := C.underlying)
    fun q : Fin 2 => if q = i then 𝟙 _ else SSet.const y
  have hXi : AreEquivalentMaps (X ≫ C.projMap i) (𝟙 _) := by simpa using hX i
  have hXj : ∀ q, q ≠ i → AreEquivalentMaps (X ≫ C.projMap q) (SSet.const y) := fun q hq => by
    simpa [hq] using hX q
  refine PreservesColimitOf.congr_diagram (d := (ι₀ ≫ k) ≫ X)
    (PreservesColimitOf.of_isColimitCylinder (k := k ≫ X) (Category.assoc _ _ _).symm
      ((C.isColimitCylinder_iff_proj (by rw [reassoc_of% hk₁, SSet.const_comp])).2 fun q => ?_)
      (by rw [Category.assoc]; exact hT X i y hXi hXj k z hk))
    (C.areEquivalentMaps_of_proj fun q => ?_)
  · rw [Category.assoc]
    by_cases hq : q = i
    · subst hq
      refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ hXi).2 ?_
      rw [Category.comp_id]
      exact hk
    · refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ (hXj q hq)).2 ?_
      rw [SSet.comp_const, SSet.const_app_vertex_o]
      exact hconst 1 y
  · rw [Category.assoc, hk₀]
    by_cases hq : q = i
    · subst hq
      simpa using hXi.precomp (d ≫ C.projMap q)
    · have := (hXj q hq).precomp (d ≫ C.projMap i)
      rw [SSet.comp_const] at this
      exact this.trans ((hother q hq) ▸ hd).symm

/-- The maps to `⟨1⟩` preserve the colimit of a diagram of which all components but one are
constant. -/
theorem preservesColimitOf_map_one_of_slot : ∀ {m : ℕ}
    (f : SegalGamma.mk m ⟶ SegalGamma.mk 1) (d : J ⟶ C.diagram.obj (SegalGamma.mk m))
    (_ : ∀ i j, i ≠ j → (∃ y, AreEquivalentMaps (d ≫ C.projMap i) (SSet.const y)) ∨
      ∃ y, AreEquivalentMaps (d ≫ C.projMap j) (SSet.const y)),
    PreservesColimitOf (C.diagram.map f) d := by
  have := C.isQuasicategory
  obtain ⟨v⟩ := hne
  intro m
  induction m with
  | zero =>
    intro f d _
    let x := d.app (op ⦋0⦌) v
    have hd : AreEquivalentMaps (SSet.const x) d := C.areEquivalentMaps_of_proj fun i ↦ i.elim0
    refine PreservesColimitOf.congr_diagram ?_ hd
    exact PreservesColimitOf.of_isColimitCylinder (k := SSet.const x) (SSet.comp_const _ _)
      (hconst _ x) (by rw [SSet.const_comp]; exact hconst _ _)
  | succ m ih =>
    intro g d hd
    let fL : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk m := ⟨Fin.lastCases none some⟩
    let g' : SegalGamma.mk m ⟶ SegalGamma.mk 1 := ⟨fun i ↦ g.toFun i.castSucc⟩
    have hfL : ∀ i, C.diagram.map fL ≫ C.projMap i = C.projMap i.castSucc := fun i ↦ by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, fL, (Fin.castSucc_lt_last i).ne']
      | cast j => simp [CategoryStruct.comp, SegalGamma.proj, fL]
    have hcast : ∀ i, (d ≫ C.diagram.map fL) ≫ C.projMap i = d ≫ C.projMap i.castSucc :=
      fun i => by rw [Category.assoc, hfL i]
    have hforget : PreservesColimitOf (C.diagram.map fL ≫ C.diagram.map g') d :=
      (C.preservesColimitOf_of_proj fun i ↦ hfL i ▸ C.preservesColimitOf_proj d _).comp
        (ih g' (d ≫ C.diagram.map fL) fun i j hij => by
          rw [hcast, hcast]
          exact hd _ _ fun e => hij (Fin.castSucc_injective _ e))
    rcases hg : g.toFun (Fin.last m) with _ | b
    · rw [show g = fL ≫ g' by
        refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
        induction j using Fin.lastCases with
        | last => simp [CategoryStruct.comp, fL, hg]
        | cast j => simp [CategoryStruct.comp, fL, g'], Functor.map_comp]
      exact hforget
    let h : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk 2 :=
      ⟨Fin.lastCases (some 1) fun i ↦ (g.toFun i.castSucc).map fun _ ↦ 0⟩
    have h₀ : C.diagram.map h ≫ C.projMap 0 = C.diagram.map fL ≫ C.diagram.map g' := by
      rw [projMap, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h, fL]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, fL, g', hj, Fin.fin_one_eq_zero]
    have h₁ : C.diagram.map h ≫ C.projMap 1 = C.projMap (Fin.last m) := by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, hj, (Fin.castSucc_lt_last j).ne]
    rw [show g = h ≫ (⟨fun _ ↦ some 0⟩ : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) by
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, h, hg, Fin.fin_one_eq_zero b]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, h, hj, Fin.fin_one_eq_zero], Functor.map_comp]
    obtain ⟨j, y, hy⟩ : ∃ j y,
        AreEquivalentMaps ((d ≫ C.diagram.map h) ≫ C.projMap j) (SSet.const y) := by
      by_cases hlast : ∃ y, AreEquivalentMaps (d ≫ C.projMap (Fin.last m)) (SSet.const y)
      · obtain ⟨y, hy⟩ := hlast
        exact ⟨1, y, by rwa [Category.assoc, h₁]⟩
      · have hall : AreEquivalentMaps (d ≫ C.diagram.map fL)
            (SSet.const ((d ≫ C.diagram.map fL).app _ v)) := C.areEquivalentMaps_of_proj fun i => by
          obtain ⟨y, hy⟩ := (hd _ _ (Fin.castSucc_lt_last i).ne).resolve_right hlast
          rw [← hcast] at hy
          rw [SSet.const_comp]
          exact hy.const_value v
        have := hall.postcomp (C.diagram.map g')
        rw [SSet.const_comp, Category.assoc, ← h₀, ← Category.assoc] at this
        exact ⟨0, _, this⟩
    refine PreservesColimitOf.comp (C.preservesColimitOf_of_proj fun i ↦ ?_)
      (preservesColimitOf_tensor_of_slot hconst hcol hT _ j hy)
    fin_cases i
    · exact h₀ ▸ hforget
    · exact h₁ ▸ C.preservesColimitOf_proj d _

end

/-- **Every map of finite pointed sets preserves the colimit of a diagram on a product of shapes
whose components depend on one index each**, for shapes with a vertex over which constant
cylinders are colimits and whose colimits exist and are preserved by the tensor product in each
variable. -/
theorem preservesColimitOf_map_of_slots {m : ℕ} {L : Fin m → SSet.{u}}
    (hne : ∀ i, Nonempty ((L i) _⦋0⦌))
    (hconst : ∀ i (k : ℕ) (x : (C.diagram.obj (SegalGamma.mk k)) _⦋0⦌),
      IsColimitCylinder (SSet.const x : L i ⊗ Δ[1] ⟶ _) x)
    (hcol : ∀ i (a : L i ⟶ C.underlying), ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hT : ∀ i, C.TensorKeepsColimitsInEachVariable (L i))
    {Y : SegalGamma} (f : SegalGamma.mk m ⟶ Y)
    (a : ∀ i, L i ⟶ C.underlying) {d : InfinityCat.piSSet L ⟶ C.diagram.obj (SegalGamma.mk m)}
    (hd : ∀ i, AreEquivalentMaps (d ≫ C.projMap i) (InfinityCat.piSSetProj i ≫ a i)) :
    PreservesColimitOf (C.diagram.map f) d := by
  classical
  have := C.isQuasicategory
  obtain ⟨n, rfl⟩ : ∃ n, Y = SegalGamma.mk n := ⟨Y.card, rfl⟩
  choose k z' hk₀ hk using fun i => hcol i (a i)
  let z : (InfinityCat.piSSet fun _ : Fin m => C.underlying) _⦋0⦌ := z'
  have hk₁ : ∀ i, ι₁ ≫ k i = SSet.const (z i) := fun i => by
    change _ = SSet.const (z' i)
    obtain ⟨H, eH, -⟩ := (hk i).exists_homotopy
    rw [← eH]
    exact H.h₁
  obtain ⟨P, hP⟩ := C.exists_proj_equivalent (K := InfinityCat.piSSet fun _ : Fin m => C.underlying)
    fun i => InfinityCat.piSSetProj i
  let c := InfinityCat.piCylinder k
  have hc₁ : ι₁ ≫ c = SSet.const z := InfinityCat.ι₁_piCylinder hk₁
  have hcP : IsColimitCylinder (c ≫ P) (P.app _ z) := by
    refine (C.isColimitCylinder_iff_proj (by rw [reassoc_of% hc₁, SSet.const_comp])).2 fun i => ?_
    rw [Category.assoc]
    refine (IsColimitCylinder.comp_iff_of_equivalent hc₁ (hP i)).2 ?_
    exact InfinityCat.isColimitCylinder_piSSetProj (fun j x => hconst j 1 x) i (hk i)
  have hdiag : AreEquivalentMaps (ι₀ ≫ c ≫ P) d := C.areEquivalentMaps_of_proj fun i => by
    have := (hP i).precomp (ι₀ ≫ c)
    rw [Category.assoc ι₀ c (InfinityCat.piSSetProj i), InfinityCat.piCylinder_proj,
      ι₀_comp_assoc, hk₀] at this
    refine AreEquivalentMaps.trans ?_ (hd i).symm
    simpa only [Category.assoc] using this
  have hg : ∀ g : SegalGamma.mk m ⟶ SegalGamma.mk 1, PreservesColimitOf (C.diagram.map g) d :=
    fun g => by
      refine PreservesColimitOf.congr_diagram (d := ι₀ ≫ c ≫ P)
        (PreservesColimitOf.of_isColimitCylinder rfl hcP ?_) hdiag
      rw [Category.assoc]
      refine InfinityCat.isColimitCylinder_piCylinder_comp (Fin m) inferInstance L
        (fun _ => C.underlying) (P ≫ C.diagram.map g) k z hk₁ fun i x => ?_
      have hins : ∀ j, AreEquivalentMaps
          ((InfinityCat.piSSetInsert (X := fun _ => C.underlying) i x ≫ P) ≫ C.projMap j)
          (InfinityCat.piSSetInsert i x ≫ InfinityCat.piSSetProj j) := fun j => by
        rw [Category.assoc]
        exact (hP j).precomp _
      have hcol' : IsColimitCylinder (k i ≫ InfinityCat.piSSetInsert i x ≫ P)
          ((InfinityCat.piSSetInsert i x ≫ P).app _ (z i)) := by
        refine (C.isColimitCylinder_iff_proj
          (by rw [reassoc_of% (hk₁ i), SSet.const_comp])).2 fun j => ?_
        rw [Category.assoc]
        refine (IsColimitCylinder.comp_iff_of_equivalent (hk₁ i) (hins j)).2 ?_
        by_cases e : j = i
        · subst e
          rw [InfinityCat.piSSetInsert_proj_self, Category.comp_id]
          exact hk j
        · rw [InfinityCat.piSSetInsert_proj_of_ne _ _ e, SSet.comp_const, SSet.const_app_vertex_o]
          exact hconst i 1 _
      have key := preservesColimitOf_map_one_of_slot (hne i) (hconst i) (hcol i) (hT i) g
        (ι₀ ≫ k i ≫ InfinityCat.piSSetInsert i x ≫ P) (fun p q hpq => ?_) _ _ rfl hcol'
      · simp only [Category.assoc] at key
        exact key
      · have hc' : ∀ j, j ≠ i → ∃ y, AreEquivalentMaps
            ((ι₀ ≫ k i ≫ InfinityCat.piSSetInsert i x ≫ P) ≫ C.projMap j) (SSet.const y) :=
          fun j hj => ⟨x j hj, by
            have := (hins j).precomp (ι₀ ≫ k i)
            rw [InfinityCat.piSSetInsert_proj_of_ne _ _ hj, SSet.comp_const] at this
            simpa only [Category.assoc] using this⟩
        by_cases hp : p = i
        · exact Or.inr (hc' q fun hq => hpq (hp.trans hq.symm))
        · exact Or.inl (hc' p hp)
  refine C.preservesColimitOf_of_proj fun i => ?_
  rw [projMap, ← Functor.map_comp]
  exact hg _

end Canon.SymmetricMonoidalQuasicategory

namespace InfinityCat.SymmetricMonoidalInfinityCategory

open Rectification in
/-- **Functors associated to edges out of `⟨m⟩` preserve the colimit of a diagram on a product of
shapes whose components depend on one index each**, for weakly contractible shapes whose colimits
exist in the underlying infinity-category and are preserved by a tensor product in each
variable. -/
theorem preservesColimitOf_of_slots (C : SymmetricMonoidalInfinityCategory.{u}) {m : ℕ}
    {L : Fin m → SSet.{u}} (hne : ∀ i, Nonempty ((L i) _⦋0⦌))
    (hL : ∀ i, Canon.IsWeakEquivalence (toPt_o (L i)))
    (hcol : ∀ i, HasColimitsOfShape (L i) (underlying C.proj : SSet.{u}))
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})}
    (hT : C.IsTensorProduct T)
    (h₁ : ∀ i y, PreservesColimitsOfShape (L i) (lift (𝟙 _) (SSet.const y) ≫ T))
    (h₂ : ∀ i x, PreservesColimitsOfShape (L i) (lift (SSet.const x) (𝟙 _) ≫ T))
    {K : SSet.{u}} (π : ∀ i, K ⟶ L i)
    (hπ : ∀ n, Function.Bijective fun (x : K.obj n) i => (π i).app n x)
    (a : ∀ i, L i ⟶ (underlying C.proj : SSet.{u}))
    {G : Fin m → ((fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho m i) (G i))
    {d : K ⟶ (fibre C.proj (NFin.pt m) : SSet.{u})}
    (hd : ∀ i, AreEquivalentMaps (d ≫ G i) (π i ≫ a i))
    {t : NFin.{u} _⦋0⦌} (f : Edge (NFin.pt m) t)
    {F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj t}
    (hF : IsAssociatedFunctor C.proj f F) : PreservesColimitOf F d := by
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  obtain ⟨n, rfl⟩ : ∃ n, t = NFin.pt n :=
    ⟨(nerveEquiv t).down, (nerveEquiv.symm_apply_apply t).symm⟩
  obtain ⟨g, rfl⟩ : ∃ g : FinPtd.of.{u} m ⟶ FinPtd.of n, f = nerve.edgeMk g :=
    ⟨nerve.homEquiv f, (nerve.homEquiv.symm_apply_apply f).symm⟩
  let S := symmetricMonoidal hq
  have := S.isQuasicategory
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  let ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}) :=
    fun m => evalFibre C.proj (FinPtd.of.{u} m)
  have hε : ∀ m, IsCategoricalEquivalence_o (ε m) := (comparison_straighten hq).1
  have hnat : ∀ {m k} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
      (F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj (NFin.pt k)),
      IsAssociatedFunctor C.proj (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
        AreEquivalentMaps (S.diagram.map g ≫ ε k) (ε m ≫ F) := fun {m k} g F hF => by
    have h : AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F) :=
      (comparison_straighten hq).2 g F hF
    obtain ⟨J, hJ⟩ := areNaturallyEquivalent_iff.1 h
    exact .of_homotopy J hJ
  -- the tensor product of the straightened diagram, one variable at a time
  have hT' : ∀ i, S.TensorKeepsColimitsInEachVariable (L i) := by
    intro i X j y hXj hXo k z hk
    obtain ⟨F₂, G₂, hF₂, hG₂, hFG⟩ := hT
    obtain ⟨J, hJ⟩ := areNaturallyEquivalent_iff.1 hFG
    obtain ⟨H, eH, -⟩ := id hk.exists_homotopy
    have hk₁ : ι₁ ≫ k = SSet.const z := eH ▸ H.h₁
    have hX : AreEquivalentMaps (X ≫ S.tensor ≫ ε 1)
        (X ≫ ε 2 ≫ lift (G₂ 0) (G₂ 1) ≫ T) :=
      ((hnat ⟨fun _ => some 0⟩ F₂ hF₂).precomp X).trans
        (((AreEquivalentMaps.of_homotopy J hJ).precomp (ε 2)).precomp X)
    have hcoord : ∀ q, AreEquivalentMaps (X ≫ ε 2 ≫ G₂ q) ((X ≫ S.projMap q) ≫ ε 1) := fun q => by
      rw [Category.assoc]
      exact ((hnat (Canon.SegalGamma.proj 2 q) (G₂ q) (hG₂ q)).precomp X).symm
    have hj : AreEquivalentMaps (X ≫ ε 2 ≫ G₂ j) (ε 1) := by
      simpa using (hcoord j).trans (hXj.postcomp (ε 1))
    have ho : ∀ q, q ≠ j → AreEquivalentMaps (X ≫ ε 2 ≫ G₂ q) (SSet.const ((ε 1).app _ y)) :=
      fun q hq => by simpa [SSet.const_comp] using (hcoord q).trans ((hXo q hq).postcomp (ε 1))
    refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
      (by rw [reassoc_of% hk₁, SSet.const_comp])).1 ?_
    simp only [Category.assoc]
    refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ hX).2 ?_
    have hk' : IsColimitCocone (k ≫ ε 1) ((ε 1).app _ z) :=
      isColimitCocone_iff_isColimitCylinder.2
        ((isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) hk₁).2 hk)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · have e : AreEquivalentMaps (X ≫ ε 2 ≫ lift (G₂ 0) (G₂ 1))
          (ε 1 ≫ lift (𝟙 _) (SSet.const ((ε 1).app _ y))) :=
        SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod (by simpa using hj)
          (by simpa [SSet.comp_const] using ho 1 (by omega))
      have e' := e.postcomp T
      simp only [Category.assoc] at e'
      refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ e').2 ?_
      have h := isColimitCocone_iff_isColimitCylinder.1 (h₁ i ((ε 1).app _ y) _ _ hk')
      rwa [Category.assoc] at h
    · have e : AreEquivalentMaps (X ≫ ε 2 ≫ lift (G₂ 0) (G₂ 1))
          (ε 1 ≫ lift (SSet.const ((ε 1).app _ y)) (𝟙 _)) :=
        SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod
          (by simpa [SSet.comp_const] using ho 0 (by omega)) (by simpa using hj)
      have e' := e.postcomp T
      simp only [Category.assoc] at e'
      refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ e').2 ?_
      have h := isColimitCocone_iff_isColimitCylinder.1 (h₂ i ((ε 1).app _ y) _ _ hk')
      rwa [Category.assoc] at h
  -- the diagram in the straightened value
  let e : K ⟶ piSSet L := piSSetLift π
  have : IsIso e := by
    have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 (hπ n)
    exact NatIso.isIso_of_isIso_app _
  obtain ⟨d', hd'⟩ := (hε m).exists_areEquivalentMaps (inv e ≫ d)
  choose a' ha' using fun i => (hε 1).exists_areEquivalentMaps (a i)
  have hcoord : ∀ i, AreEquivalentMaps (d' ≫ S.projMap i) (piSSetProj i ≫ a' i) := fun i => by
    refine AreEquivalentMaps.of_postcomp (hε 1) ?_
    rw [Category.assoc, Category.assoc]
    have h₁' : AreEquivalentMaps (d' ≫ S.projMap i ≫ ε 1) ((inv e ≫ d) ≫ G i) := by
      refine ((hnat (Canon.SegalGamma.proj m i) (G i) (hG i)).precomp d').trans ?_
      simpa only [Category.assoc] using hd'.postcomp (G i)
    refine h₁'.trans ?_
    rw [Category.assoc]
    have h₂' := (hd i).precomp (inv e)
    rw [← Category.assoc (inv e) (π i), show inv e ≫ π i = piSSetProj i from
      (IsIso.inv_comp_eq e).2 rfl] at h₂'
    exact h₂'.trans ((ha' i).symm.precomp (piSSetProj i))
  have hcol' : ∀ i (b : L i ⟶ S.underlying), ∃ k z, ι₀ ≫ k = b ∧ IsColimitCylinder k z :=
    fun i b => exists_isColimitCylinder_of_isCategoricalEquivalence (hε 1) (hcol i) b
  have key := S.preservesColimitOf_map_of_slots hne
    (fun i _ x => isColimitCylinder_const_of_contractible (hL i) x) hcol' hT'
    (⟨g⟩ : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk n) a' hcoord
  -- back in the fibres
  have hfib : PreservesColimitOf F (d' ≫ ε m) := fun k z hk₀ hk => by
    obtain ⟨H, eH, -⟩ := id hk.exists_homotopy
    have hk₁ : ι₁ ≫ k = SSet.const z := eH ▸ H.h₁
    obtain ⟨s, hs⟩ : ∃ s, s ≫ ε m = 𝟙 _ := by
      have : HasLiftingProperty (initial.to (fibre C.proj (NFin.pt m) : SSet.{u})) (ε m) :=
        rlp_evalFibre hc (FinPtd.of.{u} m) _ (.infer_property _)
      have sq : CommSq (initial.to _) (initial.to (fibre C.proj (NFin.pt m) : SSet.{u})) (ε m)
          (𝟙 _) := ⟨initial.hom_ext _ _⟩
      exact ⟨sq.lift, sq.fac_right⟩
    have hz : ι₁ ≫ k ≫ s = SSet.const (s.app _ z) := by
      rw [reassoc_of% hk₁, SSet.const_comp]
    have hsz : (ε m).app _ (s.app _ z) = z := by
      rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, hs]
      rfl
    have hlift : IsColimitCylinder (k ≫ s) (s.app _ z) := by
      refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε m) hz).1 ?_
      rw [Category.assoc, hs, Category.comp_id, hsz]
      exact hk
    have hds : AreEquivalentMaps d' (ι₀ ≫ k ≫ s) := by
      refine AreEquivalentMaps.of_postcomp (hε m) ?_
      rw [Category.assoc, Category.assoc, hs, Category.comp_id, hk₀]
      exact .refl _
    have hmap := key.congr_diagram hds _ _ rfl hlift
    obtain ⟨H', eH', -⟩ := id hmap.exists_homotopy
    have hmapε := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε n)
      (eH' ▸ H'.h₁)).2 hmap
    rw [Category.assoc] at hmapε
    have h := (IsColimitCylinder.comp_iff_of_equivalent hz (hnat _ F hF)).1 hmapε
    rwa [Category.assoc, reassoc_of% hs, NatTrans.comp_app, CategoryTheory.comp_apply, hsz] at h
  have hed : PreservesColimitOf F (e ≫ inv e ≫ d) :=
    (hfib.congr_diagram hd').precomp_iso e
  rwa [IsIso.hom_inv_id_assoc] at hed

namespace IsPresentablySymmetricMonoidal

/-- In a presentably symmetric monoidal infinity-category, functors associated to edges out of
`⟨m⟩` preserve the colimit of a diagram on a product of small weakly contractible shapes whose
components depend on one index each. -/
theorem preservesColimitOf_product {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {m : ℕ} {L : Fin m → SSet.{u}}
    (hLs : ∀ i n, Small.{w} ((L i).obj n)) (hne : ∀ i, Nonempty ((L i) _⦋0⦌))
    (hL : ∀ i, Canon.IsWeakEquivalence (toPt_o (L i)))
    {K : SSet.{u}} (π : ∀ i, K ⟶ L i)
    (hπ : ∀ n, Function.Bijective fun (x : K.obj n) i => (π i).app n x)
    (a : ∀ i, L i ⟶ (underlying C.proj : SSet.{u}))
    {G : Fin m → ((fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho m i) (G i))
    {d : K ⟶ (fibre C.proj (NFin.pt m) : SSet.{u})}
    (hd : ∀ i, AreEquivalentMaps (d ≫ G i) (π i ≫ a i))
    {t : NFin.{u} _⦋0⦌} (f : Edge (NFin.pt m) t)
    {F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj t}
    (hF : IsAssociatedFunctor C.proj f F) : PreservesColimitOf F d := by
  obtain ⟨⟨_, hX⟩, hT⟩ := hC
  obtain ⟨G₂, hG₂, -, -, s', hs', -⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨F₂, hF₂⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 2)
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  let p : Fin 2 → (U ⊗ U ⟶ U) := ![fst U U, snd U U]
  have hp : lift (G₂ 0) (G₂ 1) ≫ Pi.lift p = Pi.lift G₂ := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  have hT' : C.IsTensorProduct (Pi.lift p ≫ s' ≫ F₂) := by
    refine ⟨F₂, G₂, hF₂, hG₂, ?_⟩
    have h := hs'.comp_right F₂
    rw [Category.id_comp, ← hp, Category.assoc, Category.assoc] at h
    exact h
  exact C.preservesColimitOf_of_slots hne hL (fun i => hX.hasColimitsOfShape (hLs i)) hT'
    (fun i y => (preservesSmallColimits_iff _).1 ((hT _ hT').1 y) (L i) (hLs i))
    (fun i x => (preservesSmallColimits_iff _).1 ((hT _ hT').2 x) (L i) (hLs i))
    π hπ a hG hd f hF

/-- The same for the base changes of a presentably symmetric monoidal infinity-category, as
for its underlying monoidal infinity-category: at a vertex `s` over `⟨m⟩`, with the components of
the diagram read through an isomorphism `E` of the fibres over the top map. -/
theorem exists_preservesColimitOf_product_of_isPullback {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {X' S' : SSet.{u}} {top : X' ⟶ C.total}
    {p' : X' ⟶ S'} {g : S' ⟶ NFin.{u}} (sq : IsPullback top p' C.proj g) {m : ℕ}
    {L : Fin m → SSet.{u}}
    (hLs : ∀ i n, Small.{w} ((L i).obj n)) (hne : ∀ i, Nonempty ((L i) _⦋0⦌))
    (hL : ∀ i, Canon.IsWeakEquivalence (toPt_o (L i)))
    {K : SSet.{u}} (π : ∀ i, K ⟶ L i)
    (hπ : ∀ n, Function.Bijective fun (x : K.obj n) i => (π i).app n x)
    (a : ∀ i, L i ⟶ (underlying C.proj : SSet.{u}))
    {G : Fin m → ((fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho m i) (G i))
    {s s' : S' _⦋0⦌} (hs : g.app _ s = NFin.pt m)
    (E : (fibre p' s : SSet.{u}) ≅ (fibre C.proj (NFin.pt m) : SSet.{u}))
    (hE : E.hom ≫ (fibre C.proj (NFin.pt m)).ι = (fibre p' s).ι ≫ top)
    {d : K ⟶ (fibre p' s : SSet.{u})}
    (hd : ∀ i, AreEquivalentMaps ((d ≫ E.hom) ≫ G i) (π i ≫ a i))
    (f : Edge s s') : ∃ F, IsAssociatedFunctor p' f F ∧ PreservesColimitOf F d := by
  let f' : Edge (NFin.pt m) (g.app _ s') :=
    Edge.mk (g.app _ f.edge) ((f.map g).src_eq.trans hs) (f.map g).tgt_eq
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor f'
  refine ⟨_, IsAssociatedFunctor.of_isPullback_named sq f f' rfl hs rfl hE
    (fibreIsoOfIsPullback_hom_ι sq s') hF, fun k z hk₀ hk => ?_⟩
  have key := preservesColimitOf_product hC hLs hne hL π hπ a hG hd f' hF (k ≫ E.hom) _
    (by rw [← Category.assoc, hk₀]) (isColimitCocone_iff_isColimitCylinder.1
      (preservesColimitsOfShape_of_isIso E.hom k z (isColimitCocone_iff_isColimitCylinder.2 hk)))
  have h := isColimitCocone_iff_isColimitCylinder.1
    (preservesColimitsOfShape_of_isIso (fibreIsoOfIsPullback sq s').inv _ _
      (isColimitCocone_iff_isColimitCylinder.2 key))
  rw [Category.assoc, Category.assoc] at h
  exact h

end IsPresentablySymmetricMonoidal

end InfinityCat.SymmetricMonoidalInfinityCategory
