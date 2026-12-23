import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.RelativeLocalization.BaseChange
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# The comparison of quasi-coherent sheaves on spectra with modules over their resolutions

Let a family `q` over schemes and pointed finite sets be a localisation of the tuples of K-flat
complexes that sends strongly coCartesian maps to coCartesian edges, and let its base change to
spectra of algebras localise the tuples over spectra at the tuples of quasi-isomorphisms.  Then
global sections and semifree replacement induce a map to the base change of the family of modules
along semifree resolutions that preserves coCartesian edges.

## Main definitions and results

* `DerivedGeometry.AffineTuple k`: tuples over spectra, with `affineTupleFamily k`;
* `DerivedGeometry.exists_affineComparison`: the map.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

section

variable (k : Type u) [CommRing k]

/-- Tuples of K-flat complexes over spectra of algebras. -/
abbrev AffineTuple : Type (u + 1) :=
  (strictPullback (Scheme.KFlatTuple.proj (P := qcsSchemes k))
    ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))).FullSubcategory

/-- The tuple of an object over a spectrum. -/
abbrev affineTupleFst : AffineTuple k ⥤ Scheme.KFlatTuple (qcsSchemes k) :=
  (strictPullback _ _).ι ⋙ Comma.fst _ _

/-- The algebra and the positions of an object over a spectrum. -/
abbrev affineTupleSnd : AffineTuple k ⥤ CommAlgCat.{u} k × FinPtd.{u + 1} :=
  (strictPullback _ _).ι ⋙ Comma.snd _ _

end

variable (k : Type u) [Field k] [CharZero k]

/-- The tuples over spectra, in the family of modules. -/
def affineTupleFamily : nerve (AffineTuple k) ⟶ moduleFamily k :=
  affineFamily (affineTupleFst k) (affineTupleSnd k) (strictPullback_fst _ _)

/-- The family lies over the resolved algebras and the positions. -/
theorem affineTupleFamily_proj :
    affineTupleFamily k ≫ moduleFamilyProj k =
      nerveMap (affineTupleSnd k) ≫ (affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1} :=
  affineFamily_proj _ _ _

variable {k} {E M M₀ : SSet.{u + 1}} {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)} {θ : M ⟶ E}
  {p : M ⟶ nerve (CommAlgCat.{u} k × FinPtd.{u + 1})} {θ₀ : M₀ ⟶ moduleFamily k}
  {p₀ : M₀ ⟶ nerve (CommAlgCat.{u} k × FinPtd.{u + 1})}
  {L' : nerve (AffineTuple k) ⟶ M} {T₀ : nerve (AffineTuple k) ⟶ M₀}

/-- **The comparison over spectra**: an extension of the family of global sections along the
localisation, over the algebras and the positions, and it preserves coCartesian edges. -/
theorem exists_affineComparison (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hq : IsCoCartesianFibration q)
    (hcc : ∀ {A B : Scheme.KFlatTuple (qcsSchemes k)} (φ : A ⟶ B),
      (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsStronglyCocartesian
        ((Scheme.KFlatTuple.proj (P := qcsSchemes k)).map φ) φ →
        IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (sq : IsPullback θ p q (nerveMap ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))))
    (sq₀ : IsPullback θ₀ p₀ (moduleFamilyProj k)
      ((affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}))
    (hLθ : L' ≫ θ = nerveMap (affineTupleFst k) ≫ L)
    (hLp : L' ≫ p = nerveMap (affineTupleSnd k))
    (hTθ : T₀ ≫ θ₀ = affineTupleFamily k) (hTp : T₀ ≫ p₀ = nerveMap (affineTupleSnd k))
    (hloc : IsLocalizationAt (nerveEdges (strictClass ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
      (Scheme.KFlatTuple.verticalQuasiIso (qcsSchemes k)))) L') :
    ∃ e : M ⟶ M₀, e ≫ p₀ = p ∧
      (∀ x, IsCoCartesianEdge p x → IsCoCartesianEdge p₀ (e.app _ x)) ∧
      AreNaturallyEquivalentOver p₀ (L' ≫ e) T₀ := by
  have : Quasicategory (nerve (CommAlgCat.{u} k × FinPtd.{u + 1})) := inferInstance
  have hp := hq.of_isPullback sq
  have hp₀ := hM.of_isPullback sq₀
  have := hp.1
  have := hp₀.1
  have : Quasicategory M := quasicategory_of_innerFibration p
  have : Quasicategory M₀ := quasicategory_of_innerFibration p₀
  let b := affineTupleSnd k
  have hval : ∀ {K X Y : SSet.{u + 1}} {F : K ⟶ X} {G : X ⟶ Y} {H : K ⟶ Y} {n : SimplexCategoryᵒᵖ}
      (_ : F ≫ G = H) (z : K.obj n), G.app n (F.app n z) = H.app n z := by
    rintro K X Y F G _ n rfl z
    rfl
  have hTco : ∀ {x y : AffineTuple k} (f : x ⟶ y),
      IsCoCartesianEdge (moduleFamilyProj k) ((affineTupleFamily k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) →
      IsCoCartesianEdge p₀ (T₀.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := fun f hf =>
    IsCoCartesianEdge.of_isPullback sq₀
      ((congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (hval hTθ _)).mpr hf)
  have hb : ∀ {x y : AffineTuple k} (f : x ⟶ y),
      (nerveMap b).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (b.map f) :=
    fun f => nerveMap_app_mk₁ (F := b) f
  have hinv : ∀ e, nerveEdges (strictClass ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
      (Scheme.KFlatTuple.verticalQuasiIso (qcsSchemes k))) e →
      M₀.IsInvertibleEdge (T₀.app _ e) := by
    intro e he
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨⟨hr, hf⟩, hW⟩ := (he : strictClass _ _ f)
    change f.hom.right = eqToHom hr at hf
    have : IsIso (b.map f) := by
      change IsIso f.hom.right
      rw [hf]
      exact (eqToIso hr).isIso_hom
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hp₀.1
      (SSet.Edge.mk' (T₀.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ?_ ?_
    · exact hTco f (isCoCartesianEdge_affineFamily_of_sections _ _ _ f
        (isCoCartesianEdge_toSemifreeTuples_of_verticalQuasiIso
          (isAffineOpen_top_base (affineTupleFst k) b (strictPullback_fst _ _) x) hW))
    · exact (congrArg (SSet.IsInvertibleEdge _) ((hval hTp _).trans (hb f))).mpr
        (isInvertibleEdge_nerve_mk₁ (b.map f))
  obtain ⟨e, hep, hover⟩ :=
    exists_extension_over_of_isLocalizationAt hp₀ hloc hinv (hLp.trans hTp.symm)
  refine ⟨e, hep, fun x hx => ?_, hover⟩
  obtain ⟨H, h₀, h₁, hH⟩ := hover.areNaturallyEquivalent.symm
  have hLe : ∀ {c d : AffineTuple k} (f : c ⟶ d),
      IsCoCartesianEdge p₀ (T₀.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) →
      IsCoCartesianEdge p₀ (e.app _ (L'.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := fun f hf => by
    refine (congrArg (IsCoCartesianEdge p₀) (hval h₁.symm _)).mpr
      (isCoCartesianEdge_app_end hp₀.1 H _ ?_
        (isCoCartesianEdge_component_of_isInvertibleTransformation hp₀ hH))
    rwa [h₀]
  refine isCoCartesianEdge_app_of_representatives.{u, u + 1} hp hp₀.1
    (fun v => ∃ c : AffineTuple k, v = L'.app (op ⦋0⦌) (nerveEquiv.symm c)) (fun v => ?_) ?_ hx
  · obtain ⟨c, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt hloc v
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
    exact ⟨_, ⟨c, rfl⟩, ⟨i.symm⟩⟩
  rintro _ ⟨⟨⟨A, j, hom⟩, hA₁⟩, rfl⟩
  obtain ⟨hA, hA₂⟩ : ∃ h : (Scheme.KFlatTuple.proj (P := qcsSchemes k)).obj A =
      ((affineSchemes k).prod (𝟭 FinPtd.{u + 1})).obj j, hom = eqToHom h := hA₁
  subst hA₂
  intro j' g
  let c : AffineTuple k := ⟨⟨A, j, eqToHom hA⟩, hA, rfl⟩
  have hj : nerveEquiv (p.app _ (L'.app (op ⦋0⦌) (nerveEquiv.symm c))) = j :=
    congrArg (fun F : nerve (AffineTuple k) ⟶ nerve (CommAlgCat.{u} k × FinPtd.{u + 1}) =>
      nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm c))) hLp
  let g' : j ⟶ j' := eqToHom hj.symm ≫ g
  let f := eqToHom hA ≫ ((affineSchemes k).prod (𝟭 FinPtd.{u + 1})).map g'
  choose N v hN hv using fun l : Fin j'.2.card =>
    Scheme.ComplexMultilinearMap.exists_isUniversal f.1.unop.hom.left
      (fun i : {i : Fin A.arity // f.2 i = some l} => (A.complex i.1).obj)
      fun i => (A.complex i.1).property
  let B : Scheme.KFlatTuple (qcsSchemes k) :=
    ⟨((affineSchemes k).obj j'.1).unop, j'.2.card, fun l => ⟨N l, hN l⟩⟩
  let φ : A ⟶ B := ⟨f.1.unop.hom, f.2, v⟩
  let d : AffineTuple k := ⟨⟨B, j', 𝟙 _⟩, rfl, rfl⟩
  let χ : c ⟶ d := ObjectProperty.homMk
    { left := φ
      right := g'
      w := (Category.comp_id _).trans rfl }
  refine ⟨L'.app _ (ComposableArrows.mk₁ χ), ?_, ?_, ?_, ?_⟩
  · exact (δ_naturality_apply L' 1 _).symm.trans
      (congrArg (L'.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  · refine ((hval hLp _).trans (hb χ)).trans ?_
    refine ComposableArrows.ext₁ hj.symm rfl ?_
    exact congrArg (eqToHom hj.symm ≫ ·) (Category.comp_id g).symm
  · refine IsCoCartesianEdge.of_isPullback sq ((congrArg (IsCoCartesianEdge q)
      ((hval hLθ _).trans (congrArg (L.app (op ⦋1⦌))
        (nerveMap_app_mk₁ (F := affineTupleFst k) χ)))).mpr ?_)
    exact hcc φ (Scheme.KFlatTuple.isStronglyCocartesian_of_isUniversal φ hv)
  · exact hLe χ (hTco χ (isCoCartesianEdge_affineFamily (affineTupleFst k) b
      (strictPullback_fst _ _) χ hv))

end DerivedGeometry
