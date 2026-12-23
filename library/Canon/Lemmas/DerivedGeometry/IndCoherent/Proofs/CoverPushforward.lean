import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.QCohTStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure

/-!
# The t-structure on quasi-coherent sheaves, from pushforwards along a cover

Suppose that for two charts `i`, `j` of a finite cover some dg point `w`, their overlap, keeps
the vanishing of homology at either chart and detects, for a sheaf pushed forward from `i`, its
vanishing at `j`.  Then pushforwards keep coconnective objects coconnective: they are their
original at `i`.  And they cut truncations: if `F` is connective at `j`, the part above degree zero
of `F` at `i` pushed forward is connective at `w`, as `F` and the fibre of the map to it are, and
coconnective, hence zero at `w` and at `j`.  So the connective sheaves are the connective part of a
t-structure.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main results

* `DerivedGeometry.Prestack.isTStructure_connectiveSheaves_of_overlaps`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat

noncomputable section

namespace CategoryTheory.Triangulated

variable {T A : Type*} [Category T] [Category A] [HasZeroObject T] [HasZeroObject A]
  [Preadditive T] [Preadditive A] [HasShift T ℤ] [HasShift A ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated T] [Pretriangulated A]

/-- The fibre of a map to a pushforward is, after localising, the fibre of the map adjoint to
it. -/
theorem exists_fibre_iso_of_adjunction {L : T ⥤ A} [L.CommShift ℤ] [L.IsTriangulated] {R : A ⥤ T}
    (adj : L ⊣ R) {b : A} [IsIso (adj.counit.app b)] {F : T} {x : A} {f : x ⟶ L.obj F}
    {g : L.obj F ⟶ b} {h : b ⟶ x⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang A) :
    ∃ (K : T) (u : K ⟶ F) (v : R.obj b ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk u (adj.homEquiv F b g) v ∈ distTriang T ∧ Nonempty (L.obj K ≅ x) := by
  obtain ⟨K, u, v, hK⟩ := distinguished_cocone_triangle₁ (adj.homEquiv F b g)
  have hcomm : L.map (adj.homEquiv F b g) ≫ adj.counit.app b = 𝟙 _ ≫ g :=
    (adj.homEquiv_counit F b _).symm.trans
      (((adj.homEquiv F b).symm_apply_apply g).trans (Category.id_comp g).symm)
  obtain ⟨e, he⟩ := complete_distinguished_triangle_morphism₁ _ _
    (L.map_distinguished _ hK) hT (𝟙 _) (adj.counit.app b) hcomm
  have he' : IsIso e := isIso₁_of_isIso₂₃ (Triangle.homMk
    (L.mapTriangle.obj (Triangle.mk u (adj.homEquiv F b g) v)) (Triangle.mk f g h) e (𝟙 _)
    (adj.counit.app b) he.1 hcomm he.2)
    (L.map_distinguished _ hK) hT (IsIso.id _) (show IsIso (adj.counit.app b) from inferInstance)
  exact ⟨K, u, v, hK, ⟨@asIso _ _ _ _ e he'⟩⟩

/-- A cofibre of connective objects that is coconnective from degree one on is zero. -/
theorem isZero_of_isLE_of_isGE_one {L : T ⥤ A} [L.CommShift ℤ] [L.IsTriangulated]
    (t : TStructure A) {K F G : T} {u : K ⟶ F} {g : F ⟶ G} {v : G ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u g v ∈ distTriang T) (hK : t.le 0 (L.obj K)) (hF : t.le 0 (L.obj F))
    (hG : t.ge 1 (L.obj G)) : IsZero (L.obj G) := by
  have : t.IsLE (L.obj K) 0 := ⟨hK⟩
  have := t.isLE_shift (L.obj K) 0 1 (-1)
  have := t.isLE_of_le ((L.obj K)⟦(1 : ℤ)⟧) (-1) 0
  have : t.IsLE (L.obj G) 0 :=
    t.isLE₂ _ (rot_of_distTriang _ (L.map_distinguished _ hT)) 0 ⟨hF⟩ this
  have : t.IsGE (L.obj G) 1 := ⟨hG⟩
  exact t.isZero _ 0 1

end CategoryTheory.Triangulated

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [CategoryTheory.IsTriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [∀ v : (DGAlgebra k) _⦋0⦌, Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ (v : (DGAlgebra k) _⦋0⦌) (n : ℤ),
    (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]

/-- **The t-structure on quasi-coherent sheaves**, from the overlaps of a finite cover by
charts. -/
theorem isTStructure_connectiveSheaves_of_overlaps {κ : Type w} [Finite κ] {c : κ → AffineChart Z}
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (y.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (φ : ∀ v : (DGAlgebra k) _⦋0⦌, SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hdist' : ∀ (v : (DGAlgebra k) _⦋0⦌)
      (T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))),
      T ∈ distTriang _ ↔ IsCofiberTriangle (φ v) T)
    (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
    (hcD : SSet.IsCocomplete.{u} (QCoh Z : SSet.{u + 1}))
    (hev : ∀ y, SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z y))
    {r : ∀ i, hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh Z : SSet.{u + 1})}
    [∀ i, (r i).Full] [∀ i, (r i).Faithful]
    (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor ⊣ r i)
    (hzero : ∀ X, (∀ i,
      IsZero ((hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor.obj X)) → IsZero X)
    (hoverlap : ∀ i j, ∃ w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌,
      (∀ F n, (∀ a, ((valueTuple Z F (c i).1).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((valueTuple Z F w).obj a).toDGModule.HomologyVanishes n) ∧
      (∀ F n, (∀ a, ((valueTuple Z F (c j).1).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((valueTuple Z F w).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ b n, (∀ a, ((valueTuple Z ((r i).obj b).as.as w).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((valueTuple Z ((r i).obj b).as.as (c j).1).obj a).toDGModule.HomologyVanishes n) :
    IsTStructure (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      {F | ∀ (y : AffineChart Z) a (n : ℤ), 0 < n →
        ((valueTuple Z F y.1).obj a).toDGModule.HomologyVanishes n} := by
  have hM := fun v : (DGAlgebra k) _⦋0⦌ => isStableCategory_underlying_modProj (v := v)
  have := hD.quasicategory
  have := fun v => (hM v).quasicategory
  choose _ hex using fun y => exists_isTriangulated_of_preservesSmallColimits (hev y)
    (hM ((dgPoints.algebra Z).app _ y)).exists_zero ψ (φ _) hD.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcD fun _ => inferInstance) hdist (hdist' _)
  choose t ht using fun v => exists_tStructure_underlying_modProj (φ v) (hdist' v)
  -- vanishing at the chart of a sheaf pushed forward from it is that of its original
  have hunit : ∀ i (b : hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1})) n,
      (∀ a, ((tupleOf b.as.as.1.1).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((valueTuple Z ((r i).obj b).as.as (c i).1).obj a).toDGModule.HomologyVanishes n :=
    fun i b n hb => forall_homologyVanishes_of_iso
      (x := b.as.as) (y := (underlyingEvaluation Z (c i).1).app _ ((r i).obj b).as.as)
      (asIso ((adj i).counit.app b)).symm hb
  -- coconnective objects stay coconnective
  have hpush : ∀ (i j : κ)
      (b : (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}) _⦋0⦌),
      (∀ a m, 0 ≤ m → ((tupleOf b.1.1).obj a).toDGModule.HomologyVanishes m) →
      ∀ a m, 0 ≤ m → ((valueTuple Z ((r i).obj (hoObj b)).as.as
        (c j).1).obj a).toDGModule.HomologyVanishes m := fun i j b hb a m hm => by
    obtain ⟨w, hi, -, hpull⟩ := hoverlap i j
    exact hpull _ m (hi _ m (hunit i (hoObj b) m fun a => hb a m hm)) a
  refine isTStructure_connectiveSheaves_of_cover hT hbasic hcov hdist (fun i => φ _)
    (fun i => hdist' _) hD hcD (fun i => hev _) adj hzero hpush
    fun i j F x b f g h hT' hx hb hF => ?_
  obtain ⟨w, hi, hj, hpull⟩ := hoverlap i j
  -- the fibre of the map to the pushforward is `x` at the chart
  obtain ⟨K, u', v', hK, ⟨e⟩⟩ := exists_fibre_iso_of_adjunction (adj i) (F := hoObj F)
    (b := hoObj b) (x := hoObj x) (f := f) (g := g) (h := h) hT'
  have hKi := fun m => forall_homologyVanishes_of_iso
    (y := (underlyingEvaluation Z (c i).1).app _ K.as.as) e.symm (n := m)
  -- so the pushforward is zero at the overlap
  have hz := isZero_of_isLE_of_isGE_one
    (L := (hoFunctor.map (underlyingEvaluation Z w)).toFunctor) (t _) hK
    ((ht _ 0 _).1.2 fun a m hm => hi K.as.as m (hKi m fun a' => hx a' m (by omega)) a)
    ((ht _ 0 _).1.2 fun a m hm => hj F m (fun a' => hF a' m (by omega)) a)
    ((ht _ 1 _).2.2 fun a m hm =>
      hi _ m (hunit i (hoObj b) m fun a' => hb a' m (by omega)) a)
  -- and so at the other chart
  have hv : ∀ n a, ((valueTuple Z ((r i).obj (hoObj b)).as.as w).obj a).toDGModule.HomologyVanishes
      n := fun n a => by
    have : (t _).le 0 _ ∧ (t _).ge 1 _ :=
      ⟨((t _).isLE_of_isZero hz 0).le, ((t _).isGE_of_isZero hz 1).ge⟩
    rcases lt_or_ge n 0 with hn | hn
    · exact (ht _ 0 _).1.1 this.1 a n (by omega)
    · exact (ht _ 1 _).2.1 this.2 a n (by omega)
  have := ((t _).le_iff_isLE _ 0).1 ((ht ((dgPoints.algebra Z).app _ (c j).1) 0
    ((underlyingEvaluation Z (c j).1).app _ ((r i).obj (hoObj b)).as.as)).1.2 fun a n _ =>
      hpull _ n (hv n) a)
  have := ((t _).ge_iff_isGE _ 1).1 ((ht ((dgPoints.algebra Z).app _ (c j).1) 1
    ((underlyingEvaluation Z (c j).1).app _ ((r i).obj (hoObj b)).as.as)).2.2 fun a n _ =>
      hpull _ n (hv n) a)
  exact (t _).isZero (hoObj ((underlyingEvaluation Z (c j).1).app _
    ((r i).obj (hoObj b)).as.as)) 0 1

end DerivedGeometry.Prestack

end
