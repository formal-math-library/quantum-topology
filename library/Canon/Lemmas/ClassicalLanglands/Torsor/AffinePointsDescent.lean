import Canon.Lemmas.ClassicalLanglands.Torsor.DescendedMaps
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Torsors from compatible families on affine points

Torsors on the spectra of algebras, one for each point of a separated scheme with values in the
algebra and compatible with the maps of points, come from one torsor on the scheme.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_of_affinePoints`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.SchemeTorsor

open SieveDescent

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- An affine scheme over a ring is the spectrum of an algebra. -/
theorem exists_isoSpecAlgebra (N : Over (Spec (CommRingCat.of k))) [IsAffine N.left] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S),
      Nonempty ((Spec (.of S)).asOver (Spec (.of k)) ≅ N) := by
  let g : CommRingCat.of k ⟶ Γ(N.left, ⊤) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ N.hom.appTop
  let _ : Algebra k Γ(N.left, ⊤) := g.hom.toAlgebra
  refine ⟨Γ(N.left, ⊤), inferInstance, inferInstance, ⟨Over.isoMk N.left.isoSpec.symm ?_⟩⟩
  change N.left.isoSpec.inv ≫ N.hom = Spec.map g
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]

/-- **Two affine points of a separated scheme have a universal affine common refinement.** -/
theorem exists_commonRefinement [IsSeparated X.hom] {T T' : Type u} [CommRing T] [Algebra k T]
    [CommRing T'] [Algebra k T'] (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
    (a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (φ : T →ₐ[k] S) (φ' : T' →ₐ[k] S),
      algHomEquivSpec φ ≫ a = algHomEquivSpec φ' ≫ a' ∧
        (∀ {N : Over (Spec (CommRingCat.of k))} (u : N ⟶ (Spec (.of T)).asOver (Spec (.of k)))
          (u' : N ⟶ (Spec (.of T')).asOver (Spec (.of k))), u ≫ a = u' ≫ a' →
            ∃ m : N ⟶ (Spec (.of S)).asOver (Spec (.of k)),
              m ≫ algHomEquivSpec φ = u ∧ m ≫ algHomEquivSpec φ' = u') ∧
        ∀ {N : Over (Spec (CommRingCat.of k))} (m m' : N ⟶ (Spec (.of S)).asOver (Spec (.of k))),
          m ≫ algHomEquivSpec φ = m' ≫ algHomEquivSpec φ →
            m ≫ algHomEquivSpec φ' = m' ≫ algHomEquivSpec φ' → m = m' := by
  have : IsAffine ((Spec (.of T)).asOver (Spec (.of k))).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine ((Spec (.of T')).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec _))
  have : IsAffineHom (a'.left ≫ X.hom) := isAffineHom_of_isAffine _
  have : IsAffineHom a'.left := IsAffineHom.of_comp a'.left X.hom
  have : IsAffine (Limits.pullback a.left a'.left) :=
    isAffine_of_isAffineHom (pullback.fst a.left a'.left)
  let W : Over (Spec (CommRingCat.of k)) := Limits.pullback a a'
  have : IsAffineHom (pullback.fst a a').left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback a a').map (Over.forget _)).flip ‹IsAffineHom a'.left›
  have : IsAffine W.left := isAffine_of_isAffineHom (pullback.fst a a').left
  obtain ⟨S, _, _, ⟨e⟩⟩ := exists_isoSpecAlgebra W
  obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (e.hom ≫ pullback.fst a a')
  obtain ⟨φ', hφ'⟩ := algHomEquivSpec.surjective (e.hom ≫ pullback.snd a a')
  refine ⟨S, inferInstance, inferInstance, φ, φ', ?_, fun u u' h => ?_, fun m m' h h' => ?_⟩
  · rw [hφ, hφ', Category.assoc, Category.assoc, pullback.condition]
  · exact ⟨pullback.lift u u' h ≫ e.inv,
      by rw [hφ, Category.assoc, e.inv_hom_id_assoc]; exact pullback.lift_fst _ _ _,
      by rw [hφ', Category.assoc, e.inv_hom_id_assoc]; exact pullback.lift_snd _ _ _⟩
  · rw [hφ, ← Category.assoc, ← Category.assoc] at h
    rw [hφ', ← Category.assoc, ← Category.assoc] at h'
    exact (cancel_mono e.hom).1 (pullback.hom_ext h h')

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (U : ∀ (T : Type u) [CommRing T] [Algebra k T], ((Spec (.of T)).asOver (Spec (.of k)) ⟶ X) →
    SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k))))
  (μ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X),
      algHomEquivSpec φ ≫ a = a' → MapOver (algHomEquivSpec φ) (U T' a') (U T a))

/-- The maps of a family of torsors on points compose. -/
def IsFunctorial : Prop :=
  ∀ {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] [CommRing T'']
    [Algebra k T''] (φ : T →ₐ[k] T') (ψ : T' →ₐ[k] T'') (a : (Spec (.of T)).asOver _ ⟶ X)
    (a' : (Spec (.of T')).asOver _ ⟶ X) (a'' : (Spec (.of T'')).asOver _ ⟶ X) h h' h'',
      (μ ψ a' a'' h').hom ≫ (μ φ a a' h).hom = (μ (ψ.comp φ) a a'' h'').hom

/-- The map of an inverse image into the torsor of a point that a map to it factors through. -/
def refineMap {T S : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
    {N : Over (Spec (CommRingCat.of k))} (φ : T →ₐ[k] S)
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X)
    (h : algHomEquivSpec φ ≫ a = b) (m : N ⟶ (Spec (.of S)).asOver (Spec (.of k)))
    (u : N ⟶ (Spec (.of T)).asOver (Spec (.of k))) (hm : m ≫ algHomEquivSpec φ = u) :
    MapOver m ((U T a).pullback u) (U S b) :=
  (μ φ a b h).lift (MapOver.ofPullback (U T a) u) m hm

/-- A map of inverse images of the torsors of two points is the transition if it is the one that
the maps of the family give through every common refinement. -/
def IsTransition {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} {a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X}
    {N N' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'}
    {u : N ⟶ (Spec (.of T)).asOver (Spec (.of k))}
    {u' : N' ⟶ (Spec (.of T')).asOver (Spec (.of k))}
    (ν : MapOver g ((U T a).pullback u) ((U T' a').pullback u')) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (φ : T →ₐ[k] S) (φ' : T' →ₐ[k] S) b h h'
    (m : N ⟶ (Spec (.of S)).asOver (Spec (.of k))) (hm : m ≫ algHomEquivSpec φ = u),
    m ≫ algHomEquivSpec φ' = g ≫ u' →
      ν.hom ≫ (U T' a').pullbackFst u' =
        (refineMap U μ φ a b h m u hm).hom ≫ (μ φ' a' b h').hom

variable {U μ}

section

variable {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] [CommRing T'']
  [Algebra k T''] {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X}
  {a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X}
  {a'' : (Spec (.of T'')).asOver (Spec (.of k)) ⟶ X}
  {N N' N'' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'}
  {u : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {u' : N' ⟶ (Spec (.of T')).asOver (Spec (.of k))}
  {u'' : N'' ⟶ (Spec (.of T'')).asOver (Spec (.of k))}

/-- Passing to a finer refinement does not change the map. -/
theorem refineMap_comp (hμ : IsFunctorial U @μ) {S S' : Type u} [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] {φ : T →ₐ[k] S} (ψ : S →ₐ[k] S')
    {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} {b' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X}
    (h : algHomEquivSpec φ ≫ a = b) (hψ : algHomEquivSpec ψ ≫ b = b')
    (h' : algHomEquivSpec (ψ.comp φ) ≫ a = b') {m : N ⟶ (Spec (.of S)).asOver (Spec (.of k))}
    {m' : N ⟶ (Spec (.of S')).asOver (Spec (.of k))} (hm : m ≫ algHomEquivSpec φ = u)
    (hm' : m' ≫ algHomEquivSpec ψ = m) (hm'' : m' ≫ algHomEquivSpec (ψ.comp φ) = u) :
    (refineMap U @μ (ψ.comp φ) a b' h' m' u hm'').hom ≫ (μ ψ b b' hψ).hom =
      (refineMap U @μ φ a b h m u hm).hom := by
  refine (μ φ a b h).isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hμ φ ψ a b b' h hψ h', refineMap, MapOver.lift_hom_fst, refineMap,
      MapOver.lift_hom_fst]
  · rw [Category.assoc, (μ ψ b b' hψ).isPullback.w,
      reassoc_of% (refineMap U @μ (ψ.comp φ) a b' h' m' u hm'').isPullback.w,
      (refineMap U @μ φ a b h m u hm).isPullback.w, hm']

/-- The map of an identity is the identity. -/
theorem map_id_of_isFunctorial (hμ : IsFunctorial U @μ)
    (h : algHomEquivSpec (AlgHom.id k T) ≫ a = a) :
    (μ (AlgHom.id k T) a a h).hom = 𝟙 _ :=
  congrArg MapOver.hom ((μ (AlgHom.id k T) a a h).hom_ext_of_comp
    (m' := MapOver.idMap (U T a) (Over.OverMorphism.ext (Spec.map_id (CommRingCat.of T))))
    ((hμ _ _ a a a h h h).trans (Category.id_comp _).symm))

variable [IsSeparated X.hom]

/-- **Transitions exist.** -/
theorem exists_isTransition (hμ : IsFunctorial U @μ) (w : u ≫ a = g ≫ u' ≫ a') :
    ∃ ν : MapOver g ((U T a).pullback u) ((U T' a').pullback u'), IsTransition U @μ ν := by
  obtain ⟨W, _, _, p, p', hp, hex, hext⟩ := exists_commonRefinement a a'
  obtain ⟨m, hm, hm'⟩ := hex u (g ≫ u') (by rw [w, Category.assoc])
  refine ⟨(MapOver.ofPullback (U T' a') u').lift
    ((refineMap U @μ p a _ rfl m u hm).compOver (μ p' a' _ hp.symm) hm') g rfl,
    fun S _ _ φ φ' b h h' n hn hn' => ?_⟩
  obtain ⟨l, hl, hl'⟩ := hex (algHomEquivSpec φ) (algHomEquivSpec φ') (h.trans h'.symm)
  obtain ⟨ψ, rfl⟩ := algHomEquivSpec.surjective l
  rw [← algHomEquivSpec_comp] at hl hl'
  obtain rfl := algHomEquivSpec.injective hl
  obtain rfl := algHomEquivSpec.injective hl'
  have hψb : algHomEquivSpec ψ ≫ algHomEquivSpec p ≫ a = b := by
    rw [← Category.assoc, ← algHomEquivSpec_comp, h]
  have hψm : n ≫ algHomEquivSpec ψ = m := hext _ _
    (by rw [Category.assoc, ← algHomEquivSpec_comp, hn, hm])
    (by rw [Category.assoc, ← algHomEquivSpec_comp, hn', hm'])
  refine (MapOver.lift_hom_fst _ _ _ _).trans ?_
  rw [← hμ p' ψ a' _ b hp.symm hψb h', ← Category.assoc, refineMap_comp hμ ψ rfl hψb h hm hψm hn]
  rfl

omit [IsSeparated X.hom] in
/-- The transition from an inverse image to itself is the identity. -/
theorem IsTransition.hom_eq_id {g : N ⟶ N}
    {ν : MapOver g ((U T a).pullback u) ((U T a).pullback u)} (hν : IsTransition U @μ ν)
    (hg : g = 𝟙 N) : ν.hom = 𝟙 _ := by
  refine ((U T a).isPullback_pullbackFst u).hom_ext ?_ ?_
  · have hid : algHomEquivSpec (AlgHom.id k T) = 𝟙 _ :=
      Over.OverMorphism.ext (Spec.map_id (CommRingCat.of T))
    have h : algHomEquivSpec (AlgHom.id k T) ≫ a = a := by rw [hid, Category.id_comp]
    rw [hν T (AlgHom.id k T) (AlgHom.id k T) a h h u (by rw [hid, Category.comp_id])
      (by rw [hid, hg, Category.id_comp, Category.comp_id]), refineMap, MapOver.lift_hom_fst,
      Category.id_comp]
    rfl
  · rw [ν.isPullback.w, Category.id_comp, hg, Category.comp_id]

/-- Transitions compose. -/
theorem IsTransition.hom_comp (hμ : IsFunctorial U @μ) {g' : N' ⟶ N''} {g'' : N ⟶ N''}
    (hg : g ≫ g' = g'') (w : u ≫ a = g ≫ u' ≫ a') (w' : u' ≫ a' = g' ≫ u'' ≫ a'')
    {ν : MapOver g ((U T a).pullback u) ((U T' a').pullback u')} (hν : IsTransition U @μ ν)
    {ν' : MapOver g' ((U T' a').pullback u') ((U T'' a'').pullback u'')}
    (hν' : IsTransition U @μ ν')
    {ν'' : MapOver g'' ((U T a).pullback u) ((U T'' a'').pullback u'')}
    (hν'' : IsTransition U @μ ν'') : ν.hom ≫ ν'.hom = ν''.hom := by
  obtain ⟨W, _, _, p, p', hp, hW, -⟩ := exists_commonRefinement a a'
  obtain ⟨V, _, _, q, q'', hq, hV, -⟩ := exists_commonRefinement (algHomEquivSpec p ≫ a) a''
  obtain ⟨m, hm, hm'⟩ := hW u (g ≫ u') (by rw [w, Category.assoc])
  obtain ⟨n, hn, hn''⟩ := hV m (g'' ≫ u'')
    (by rw [← Category.assoc, hm, w, w', ← hg, Category.assoc, Category.assoc])
  let b := algHomEquivSpec q ≫ algHomEquivSpec p ≫ a
  have h₁ : algHomEquivSpec (q.comp p) ≫ a = b := by rw [algHomEquivSpec_comp, Category.assoc]
  have h₂ : algHomEquivSpec (q.comp p') ≫ a' = b := by
    rw [algHomEquivSpec_comp, Category.assoc, ← hp]
  have h₃ : algHomEquivSpec q'' ≫ a'' = b := hq.symm
  have k₁ : n ≫ algHomEquivSpec (q.comp p) = u := by
    rw [algHomEquivSpec_comp, ← Category.assoc, hn, hm]
  have k₂ : n ≫ algHomEquivSpec (q.comp p') = g ≫ u' := by
    rw [algHomEquivSpec_comp, ← Category.assoc, hn, hm']
  refine ((U T'' a'').isPullback_pullbackFst u'').hom_ext ?_ ?_
  · rw [hν'' V (q.comp p) q'' b h₁ h₃ n k₁ hn'', Category.assoc]
    obtain ⟨W', _, _, r, r'', hr, hW', hext⟩ := exists_commonRefinement a' a''
    obtain ⟨m', hm₁, hm₂⟩ := hW' u' (g' ≫ u'') (by rw [w', Category.assoc])
    obtain ⟨l, hl, hl'⟩ := hW' (algHomEquivSpec (q.comp p')) (algHomEquivSpec q'')
      (h₂.trans h₃.symm)
    obtain ⟨ψ, rfl⟩ := algHomEquivSpec.surjective l
    rw [hν' W' r r'' _ rfl hr.symm m' hm₁ hm₂]
    have hψb : algHomEquivSpec ψ ≫ algHomEquivSpec r ≫ a' = b := by
      rw [← Category.assoc, hl, h₂]
    have hrψ : algHomEquivSpec (ψ.comp r) ≫ a' = b := by
      rw [algHomEquivSpec_comp, Category.assoc, hψb]
    have hr''ψ : algHomEquivSpec (ψ.comp r'') ≫ a'' = b := by
      rw [algHomEquivSpec_comp, hl', h₃]
    have hn' : n ≫ algHomEquivSpec ψ = g ≫ m' := hext _ _
      (by rw [Category.assoc, hl, k₂, Category.assoc, hm₁])
      (by rw [Category.assoc, hl', hn'', ← hg, Category.assoc, Category.assoc, hm₂])
    have e' : ν.hom ≫ (refineMap U @μ r a' _ rfl m' u' hm₁).hom =
        (refineMap U @μ (q.comp p) a b h₁ n u k₁).hom ≫ (μ ψ _ b hψb).hom := by
      refine (μ r a' _ rfl).isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, refineMap, MapOver.lift_hom_fst, Category.assoc,
          hμ r ψ a' _ b rfl hψb hrψ]
        exact hν V (q.comp p) (ψ.comp r) b h₁ hrψ n k₁
          (by rw [algHomEquivSpec_comp, hl, k₂])
      · rw [Category.assoc, Category.assoc, (μ ψ _ b hψb).isPullback.w,
          reassoc_of% (refineMap U @μ (q.comp p) a b h₁ n u k₁).isPullback.w,
          (refineMap U @μ r a' _ rfl m' u' hm₁).isPullback.w, reassoc_of% ν.isPullback.w, hn']
    rw [reassoc_of% e', hμ r'' ψ a'' _ b hr.symm hψb hr''ψ]
    have : ψ.comp r'' = q'' := algHomEquivSpec.injective (by rw [algHomEquivSpec_comp, hl'])
    subst this
    rfl
  · rw [Category.assoc, ν'.isPullback.w, reassoc_of% ν.isPullback.w, hg, ν''.isPullback.w]

end

/-- A torsor maps to its inverse image along the identity. -/
def toSelfPullback {Y : Over (Spec (CommRingCat.of k))} (Q : SchemeTorsor G Y) :
    MapOver (𝟙 Y) Q (Q.pullback (𝟙 Y)) :=
  (MapOver.ofPullback Q (𝟙 Y)).lift (MapOver.idMap Q rfl) (𝟙 Y) (Category.id_comp _)

/-- The maps to the inverse images along identities commute with the transition. -/
theorem toSelfPullback_comp_transition (hμ : IsFunctorial U @μ) {T T' : Type u} [CommRing T]
    [Algebra k T] [CommRing T'] [Algebra k T'] {φ : T →ₐ[k] T'}
    {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} {a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X}
    (h : algHomEquivSpec φ ≫ a = a')
    {t : MapOver (algHomEquivSpec φ) ((U T' a').pullback (𝟙 _)) ((U T a).pullback (𝟙 _))}
    (ht : IsTransition U @μ t) :
    (μ φ a a' h).hom ≫ (toSelfPullback (U T a)).hom =
      (toSelfPullback (U T' a')).hom ≫ t.hom := by
  let s := toSelfPullback (U T a)
  let s' := toSelfPullback (U T' a')
  have hid : algHomEquivSpec (AlgHom.id k T') = 𝟙 _ :=
    Over.OverMorphism.ext (Spec.map_id (CommRingCat.of T'))
  refine ((U T a).isPullback_pullbackFst (𝟙 _)).hom_ext ?_ ?_
  · have e₁ : s.hom ≫ (U T a).pullbackFst (𝟙 _) = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
    have e₂ : s'.hom ≫ (U T' a').pullbackFst (𝟙 _) = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
    have e₃ : (refineMap U @μ (AlgHom.id k T') a' a' (by rw [hid, Category.id_comp]) (𝟙 _) (𝟙 _)
        (by rw [hid, Category.comp_id])).hom = (U T' a').pullbackFst (𝟙 _) := by
      have h₃ : (refineMap U @μ (AlgHom.id k T') a' a' (by rw [hid, Category.id_comp]) (𝟙 _) (𝟙 _)
          (by rw [hid, Category.comp_id])).hom ≫ _ = _ := MapOver.lift_hom_fst _ _ _ _
      rw [map_id_of_isFunctorial hμ, Category.comp_id] at h₃
      exact h₃
    rw [Category.assoc, e₁, Category.comp_id, Category.assoc,
      ht T' (AlgHom.id k T') φ a' (by rw [hid, Category.id_comp]) h (𝟙 _)
        (by rw [hid, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]),
      e₃, reassoc_of% e₂]
  · rw [Category.assoc, s.isPullback.w, reassoc_of% (μ φ a a' h).isPullback.w, Category.assoc,
      t.isPullback.w, reassoc_of% s'.isPullback.w, Category.comp_id]

variable (X) in
/-- The sieve of the maps to `X` that factor through a point with values in an algebra. -/
def pointsSieve : Sieve X.left where
  arrows _ f := ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T)
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
    (m : Over.mk (f ≫ X.hom) ⟶ (Spec (.of T)).asOver (Spec (.of k))),
      m ≫ a = Over.homMk (U := Over.mk (f ≫ X.hom)) f rfl
  downward_closed := by
    rintro N N' f ⟨T, _, _, a, m, hm⟩ g
    let g' : Over.mk ((g ≫ f) ≫ X.hom) ⟶ Over.mk (f ≫ X.hom) :=
      Over.homMk g (Category.assoc _ _ _).symm
    exact ⟨T, inferInstance, inferInstance, a, g' ≫ m,
      (Category.assoc g' m a).trans ((congrArg (g' ≫ ·) hm).trans (Over.OverMorphism.ext rfl))⟩

/-- A point is a member of the sieve of points. -/
theorem left_mem_pointsSieve {T : Type u} [CommRing T] [Algebra k T]
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) : pointsSieve X a.left :=
  ⟨T, inferInstance, inferInstance, a,
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w a).symm),
    Over.OverMorphism.ext (Category.id_comp _)⟩

variable (X) in
/-- The points cover. -/
theorem pointsSieve_mem : pointsSieve X ∈ Scheme.fppfTopology X.left := by
  let 𝒰 := X.left.affineCover
  refine Scheme.fppfTopology.superset_covering ?_
    (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (Scheme.Cover.mem_grothendieckTopology 𝒰))
  rw [Sieve.ofArrows]
  refine (Sieve.generate_le_iff _ _).2 ?_
  rintro _ _ ⟨x⟩
  have : IsAffine (Over.mk (𝒰.f x ≫ X.hom)).left := inferInstanceAs (IsAffine (𝒰.X x))
  obtain ⟨T, _, _, ⟨e⟩⟩ := exists_isoSpecAlgebra (Over.mk (𝒰.f x ≫ X.hom))
  exact ⟨T, inferInstance, inferInstance,
    e.hom ≫ Over.homMk (U := Over.mk (𝒰.f x ≫ X.hom)) (𝒰.f x) rfl, e.inv,
    Iso.inv_hom_id_assoc _ _⟩

/-- The maps of two points through transitions to members commute with the map of the points. -/
theorem map_comp_pointMap [IsSeparated X.hom] (hμ : IsFunctorial U @μ) {T T' A A' : Type u}
    [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] {φ : T →ₐ[k] T'}
    {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} {a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X}
    (h : algHomEquivSpec φ ≫ a = a') {M M' : Over (Spec (CommRingCat.of k))}
    {α : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {α' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X}
    {m : M ⟶ (Spec (.of A)).asOver (Spec (.of k))} {m' : M' ⟶ (Spec (.of A')).asOver (Spec (.of k))}
    {γ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ M} {γ' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ M'}
    {f : M' ⟶ M} (hw : 𝟙 _ ≫ a = γ ≫ m ≫ α) (hw' : 𝟙 _ ≫ a' = γ' ≫ m' ≫ α')
    (w : m' ≫ α' = f ≫ m ≫ α) (hv : algHomEquivSpec φ ≫ γ = γ' ≫ f)
    {σ : MapOver γ ((U T a).pullback (𝟙 _)) ((U A α).pullback m)} (hσ : IsTransition U @μ σ)
    {σ' : MapOver γ' ((U T' a').pullback (𝟙 _)) ((U A' α').pullback m')}
    (hσ' : IsTransition U @μ σ')
    {ν : MapOver f ((U A' α').pullback m') ((U A α).pullback m)} (hν : IsTransition U @μ ν)
    {Z : Over (Spec (CommRingCat.of k))} {e : ((U A α).pullback m).tot ⟶ Z}
    {e' : ((U A' α').pullback m').tot ⟶ Z} (he : ν.hom ≫ e = e') :
    (μ φ a a' h).hom ≫ ((toSelfPullback (U T a)).hom ≫ σ.hom) ≫ e =
      ((toSelfPullback (U T' a')).hom ≫ σ'.hom) ≫ e' := by
  obtain ⟨t, ht⟩ := exists_isTransition hμ (g := algHomEquivSpec φ)
    (show 𝟙 _ ≫ a' = algHomEquivSpec φ ≫ 𝟙 _ ≫ a by rw [Category.id_comp, Category.id_comp, h])
  obtain ⟨t', ht'⟩ := exists_isTransition hμ (g := γ' ≫ f)
    (show 𝟙 _ ≫ a' = (γ' ≫ f) ≫ m ≫ α by rw [hw', Category.assoc, w])
  have hs := toSelfPullback_comp_transition hμ h ht
  rw [Category.assoc, Category.assoc, reassoc_of% hs, ← he, ← Category.assoc t.hom,
    ← Category.assoc σ'.hom,
    ht.hom_comp hμ hv (show 𝟙 _ ≫ a' = _ by rw [Category.id_comp, Category.id_comp, h]) hw hσ ht',
    hσ'.hom_comp hμ rfl hw' w hν ht']

/-- **A compatible family of torsors on affine points comes from a torsor.** -/
theorem exists_of_affinePoints [IsSeparated X.hom] [IsAffineHom G.hom]
    (hμ : IsFunctorial U @μ) :
    ∃ (P : SchemeTorsor G X) (e : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X), MapOver a (U T a) P),
      ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
        (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (a') (h : algHomEquivSpec φ ≫ a = a'),
          (μ φ a a' h).hom ≫ (e T a).hom = (e T' a').hom := by
  let R : Sieve X.left := pointsSieve X
  choose A _ _ α m hm using fun i : R.arrows.category =>
    (show ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T)
      (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
      (m : member i ⟶ (Spec (.of T)).asOver (Spec (.of k))), m ≫ a = memberι i from i.property)
  have w : ∀ {i j : R.arrows.category} (f : i ⟶ j), m i ≫ α i = memberMap f ≫ m j ≫ α j :=
    fun {i j} f => by rw [hm, hm, memberMap_memberι]
  choose ν hν using fun (i j : R.arrows.category) (f : i ⟶ j) =>
    exists_isTransition hμ (g := memberMap f) (w f)
  obtain ⟨P, e, he⟩ := exists_descended (pointsSieve_mem X)
    (fun i : R.arrows.category => (U (A i) (α i)).pullback (m i)) (fun {i j} f => ν i j f)
    (fun i => (hν i i (𝟙 i)).hom_eq_id (Over.OverMorphism.ext rfl))
    (fun {i j l} f f' => ((hν i j f).hom_comp hμ
      (show memberMap f ≫ memberMap f' = memberMap (f ≫ f') from Over.OverMorphism.ext rfl)
      (w f) (w f') (hν j l f') (hν i l (f ≫ f'))).symm)
  -- the member of a point and the map to it
  let idx : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (_ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X), R.arrows.category := fun a =>
    ⟨Over.mk a.left, left_mem_pointsSieve a⟩
  let γ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X),
      (Spec (.of T)).asOver (Spec (.of k)) ⟶ member (idx a) := fun a =>
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w a))
  have hγ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X), γ a ≫ memberι (idx a) = a := fun a =>
    Over.OverMorphism.ext (Category.id_comp _)
  have hw : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X),
      𝟙 _ ≫ a = γ a ≫ m (idx a) ≫ α (idx a) := fun a => by rw [hm, hγ, Category.id_comp]
  choose σ hσ using fun (T : Type u) (_ : CommRing T) (_ : Algebra k T)
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) => exists_isTransition hμ (hw a)
  refine ⟨P, fun T _ _ a =>
    ((toSelfPullback (U T a)).compOver (σ T _ _ a) (Category.id_comp _)).compOver (e _) (hγ a),
    fun {T T'} _ _ _ _ φ a a' h => ?_⟩
  let v : idx a' ⟶ idx a :=
    ObjectProperty.homMk (Over.homMk (algHomEquivSpec φ).left (congrArg Over.Hom.left h))
  have hv : algHomEquivSpec φ ≫ γ a = γ a' ≫ memberMap v :=
    Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact map_comp_pointMap hμ h (hw a) (hw a') (w v) hv (hσ T _ _ a) (hσ T' _ _ a') (hν _ _ v)
    (he v)

end AlgebraicGeometry.SchemeTorsor
