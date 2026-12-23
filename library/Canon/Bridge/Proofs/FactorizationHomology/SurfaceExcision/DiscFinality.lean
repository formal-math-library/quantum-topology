import Canon.Bridge.Proofs.FactorizationHomology.Finality.ArrowNerve
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiscCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceCover
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit

/-!
# The discs in a cover are final in the disks over a surface

Let a family of open subsets of a surface, or of one of its open subsets, contain each finite set
of points in planes in a member.  The open subsets in the members that are images of disjoint
unions of planes give a map to the slice over the surface in the coherent nerve of surfaces, and
colimit cylinders on the disks over the surface restrict along it to colimit cylinders.  The
framed images need not be disks strictly, so the slice is first enlarged to all surfaces onto
which disks embed surjectively, by comparing both with chosen parametrisations.

## Main definitions

* `FactorizationHomology.Surface.IsDiscOpen`
* `FactorizationHomology.Surface.discsSlim`

## Main results

* `FactorizationHomology.Surface.isColimitCylinder_discsSlim`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open InfinityCat.OperadicNerve (Objects)
open SSet.coneSlice (Arrow point factorPart arrowsMap arrowsAt IsGrowing)
open SSet.overVertex (fullSlice)

universe u

noncomputable section

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- The open subsets that are images of disjoint unions of planes. -/
def IsDiscOpen (M : Surface.{u} s) (V : Opens M) : Prop :=
  ∃ (D : Surface.{u} s) (g : D ⟶ M), D.IsDiskUnion false ∧
    range (Hom.toContinuousMap g) = (V : Set M)

/-- The vertices onto which disjoint unions of planes embed surjectively. -/
def IsDiscImageVertex (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) : Prop :=
  ∃ (D : Surface.{u} s) (g : D ⟶ surfaceAt z),
    D.IsDiskUnion false ∧ Function.Surjective (Hom.toContinuousMap g)

theorem IsDiskVertex.isDiscImageVertex {z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌}
    (h : IsDiskVertex z) : IsDiscImageVertex z :=
  ⟨_, 𝟙 _, h, fun x ↦ ⟨x, by rw [Hom.toContinuousMap_id]; rfl⟩⟩

/-- An embedding onto its target has an inverse. -/
theorem exists_inverse_of_surjective {D N : Surface.{u} s} (g : D ⟶ N)
    (hg : Function.Surjective (Hom.toContinuousMap g)) :
    ∃ h : N ⟶ D, g ≫ h = 𝟙 D ∧ h ≫ g = 𝟙 N := by
  obtain ⟨h, hh⟩ := exists_comp_eq_of_range_subset g (𝟙 N) fun x _ ↦ hg x
  have := mono_of_hom g
  exact ⟨h, by rw [← cancel_mono g, Category.assoc, hh, Category.comp_id, Category.id_comp], hh⟩

theorem range_ofRestrict (M : Surface.{u} s) (V : Opens M) :
    range (Hom.toContinuousMap (M.ofRestrict V)) = (V : Set M) :=
  Set.ext fun x ↦ ⟨fun ⟨v, hv⟩ ↦ hv ▸ (toContinuousMap_ofRestrict M V v).symm ▸ v.2,
    fun hx ↦ ⟨⟨x, hx⟩, toContinuousMap_ofRestrict M V ⟨x, hx⟩⟩⟩


section Cover

variable {N : Surface.{u} s} {P : Type (u + 1)} [Preorder P] {W : P → Opens N}

/-- Disjoint unions of planes in a cover model the embeddings of any surface onto which a
disjoint union of planes embeds surjectively. -/
theorem isWeakEquivalence_snd_upPart_of_surjective (hord : ∀ b b', W b ≤ W b' ↔ b ≤ b')
    (𝒱 : Set (Opens N))
    (hdisc : ∀ b, ∃ (D₀ : Surface.{u} s) (g : D₀ ⟶ N),
      D₀.IsDiskUnion false ∧ (W b : Set N) ⊆ range (Hom.toContinuousMap g))
    (hsub : ∀ b, ∃ U ∈ 𝒱, W b ≤ U)
    (hall : ∀ (D' : Surface.{u} s) (j : D' ⟶ N), D'.IsDiskUnion false →
      (∃ U ∈ 𝒱, range (Hom.toContinuousMap j) ⊆ (U : Set N)) →
        ∃ b, (W b : Set N) = range (Hom.toContinuousMap j))
    (hcov : ∀ S : Set N, S.Finite →
      (∀ x ∈ S, ∃ f : plane.{u} s ⟶ N, x ∈ range (Hom.toContinuousMap f)) →
        ∃ U ∈ 𝒱, S ⊆ (U : Set N))
    {z' : (SimplicialNerve (Cat.{u} s)) _⦋0⦌} (hz : IsDiscImageVertex z') :
    Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t : (CategoryTheory.nerve P) _⦋0⦌ ↦ SSet.coneSlice.upPart.{u + 1}
        (factorPart (embeddingArrow (N.ofRestrict (W (t.obj 0)))) (point z'))).ι ≫
          snd (CategoryTheory.nerve P) (SSet.coneSlice.homSpace z' (nerveVertex N))) := by
  obtain ⟨D, g, hD, hg⟩ := hz
  obtain ⟨g', hgg', hg'g⟩ := exists_inverse_of_surjective g hg
  have h₁ := isWeakEquivalence_snd_rangeUp_discs (M := N) hord hD 𝒱 hdisc hsub hall hcov
  let e : TopCat.toSSet.obj (homTop (surfaceAt z') N) ≅ TopCat.toSSet.obj (homTop D N) :=
    TopCat.toSSet.mapIso
      { hom := TopCat.ofHom ⟨fun f ↦ ULift.up (g ≫ f.down), continuous_uliftUp.comp
          (((Surface.continuous_comp.{u} s _ _ _).comp
            (continuous_const.prodMk continuous_id)).comp continuous_uliftDown)⟩
        inv := TopCat.ofHom ⟨fun f ↦ ULift.up (g' ≫ f.down), continuous_uliftUp.comp
          (((Surface.continuous_comp.{u} s _ _ _).comp
            (continuous_const.prodMk continuous_id)).comp continuous_uliftDown)⟩
        hom_inv_id := by
          ext f
          exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.down) hg'g).trans
              (Category.id_comp _)))
        inv_hom_id := by
          ext f
          exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.down) hgg').trans
              (Category.id_comp _))) }
  have hpre : ∀ t : (CategoryTheory.nerve P) _⦋0⦌,
      ((TopCat.singPart (homTop D N) (rangeUp D (W (t.obj 0) : Set N))).preimage e.hom).preimage
          (homSpaceIso z' N).hom =
        SSet.coneSlice.upPart.{u + 1}
          (factorPart (embeddingArrow (N.ofRestrict (W (t.obj 0)))) (point z')) := fun t ↦ by
    rw [← preimage_homSpaceIso z' (W (t.obj 0))]
    refine congrArg (fun A ↦ Subfunctor.preimage A (homSpaceIso z' N).hom) ?_
    refine Subfunctor.ext (funext fun L ↦ Set.ext fun σ ↦ forall_congr' fun p ↦ ?_)
    show range (Hom.toContinuousMap (g ≫ _)) ⊆ _ ↔ range _ ⊆ _
    rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp, hg.range_eq, image_univ]
    rfl
  rw [← funext hpre]
  exact (SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ (homSpaceIso z' N)).2
    ((SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ e).2 h₁)

/-- Arrows with the members as images restrict colimit cylinders on a part of the slice to
colimit cylinders. -/
theorem exists_isColimitCylinder_arrowsMap_iff (hW : Monotone W)
    {Q : (SimplicialNerve (Cat.{u} s)) _⦋0⦌ → Prop} {S : P → Surface.{u} s}
    (g : ∀ b, S b ⟶ N) (hg : ∀ b, range (Hom.toContinuousMap (g b)) = (W b : Set N))
    (hQS : ∀ b, Q (nerveVertex (S b)))
    (hcover : ∀ z', Q z' → Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t : (CategoryTheory.nerve P) _⦋0⦌ ↦ SSet.coneSlice.upPart.{u + 1}
        (factorPart (embeddingArrow (N.ofRestrict (W (t.obj 0)))) (point z'))).ι ≫
          snd (CategoryTheory.nerve P) (SSet.coneSlice.homSpace z' (nerveVertex N))))
    {Y : SSet.{u + 1}} [SSet.Quasicategory Y]
    {k : (fullSlice (nerveVertex N) Q : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) :
    ∃ (hG : IsGrowing fun t : (CategoryTheory.nerve P) _⦋0⦌ ↦
        (embeddingArrow (g (t.obj 0)) : Arrow (point (nerveVertex N))))
      (hQ : ∀ (t : (CategoryTheory.nerve P) _⦋0⦌) z', point z' = toCat (S (t.obj 0)) → Q z'),
      SSet.IsColimitCylinder (arrowsMap hG hQ ▷ Δ[1] ≫ k) z ↔ SSet.IsColimitCylinder k z := by
  let T : SSet.{u + 1} := CategoryTheory.nerve P
  have hfp : ∀ t : T _⦋0⦌, factorPart (embeddingArrow (g (t.obj 0))) =
      factorPart (embeddingArrow (N.ofRestrict (W (t.obj 0)))) := fun t ↦
    ((rangePart_eq_factorPart (g (t.obj 0)) (hg _)).symm.trans
      (rangePart_eq_factorPart (N.ofRestrict (W (t.obj 0))) (range_ofRestrict _ _)) :)
  have hmono : ∀ (e : T _⦋1⦌) (A : Cat.{u} s),
      factorPart (embeddingArrow (g ((T.δ 1 e).obj 0))) A ≤
        factorPart (embeddingArrow (g ((T.δ 0 e).obj 0))) A := fun e A ↦
    ((congrFun (rangePart_eq_factorPart (g _) (hg _)) A).ge.trans
      (rangePart_mono (hW (leOfHom (e.map' 0 1))) A)).trans
      (congrFun (rangePart_eq_factorPart (g _) (hg _)) A).le
  have heq : ∀ z', (fun t : T _⦋0⦌ ↦ SSet.coneSlice.upPart.{u + 1}
      (factorPart (embeddingArrow (g (t.obj 0))) (point z'))) =
      fun t : T _⦋0⦌ ↦ SSet.coneSlice.upPart.{u + 1}
        (factorPart (embeddingArrow (N.ofRestrict (W (t.obj 0)))) (point z')) := fun z' ↦
    funext fun t ↦ congrArg (fun A ↦ SSet.coneSlice.upPart.{u + 1} (A (point z'))) (hfp t)
  have hcover' : ∀ z', Q z' → Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t : T _⦋0⦌ ↦ SSet.coneSlice.upPart.{u + 1}
        (factorPart (embeddingArrow (g (t.obj 0))) (point z'))).ι ≫
          snd T (SSet.coneSlice.homSpace z' (nerveVertex N))) := fun z' hz' ↦
    (heq z').symm ▸ hcover z' hz'
  have hQ : ∀ (t : T _⦋0⦌) z', point z' = toCat (S (t.obj 0)) → Q z' := fun t z' hz' ↦
    (SSet.coneSlice.vertex_ext (τ := nerveVertex (S (t.obj 0))) hz') ▸ hQS _
  refine ⟨SSet.coneSlice.isGrowing_of_factorPart_le hmono, hQ,
    SSet.coneSlice.isColimitCylinder_arrowsMap_iff_of_cover _ hQ hmono
      (fun t : T _⦋0⦌ ↦ nerveVertex (S (t.obj 0))) (fun _ ↦ rfl) (fun z' ↦ kanComplex_homSpace z' N)
      (fun (t : T _⦋0⦌) z' ↦ (hfp t).symm ▸ kanComplex_upPart z' (W (t.obj 0)))
      (fun z' hz' ↦ ?_) ?_⟩
  · exact hcover' z' hz'
  · exact hk

end Cover

variable (M : Surface.{u} s)

/-- The inclusion of an element of the open subsets followed by the surface into the surface. -/
abbrev overMap (a : M.OpensOver) : M.opensSurface a ⟶ M :=
  M.opensHom (a := a) (b := ⊤) le_top

theorem opensHom_comp_overMap {a b : M.OpensOver} (h : a ≤ b) :
    M.opensHom h ≫ M.overMap b = M.overMap a :=
  M.opensHom_comp h le_top

theorem range_overMap_opens (V : Opens M) :
    range (Hom.toContinuousMap (M.overMap (ULift.up V : ULift.{u + 1} (Opens M)))) =
      (V : Set M) :=
  range_ofRestrict M V

/-- The open subsets followed by the surface in the simplicial category of surfaces. -/
def opensCat : M.OpensOver ⥤ Cat.{u} s where
  obj a := toCat (M.opensSurface a)
  map f := M.opensHom (leOfHom f)
  map_id a := M.opensHom_refl a
  map_comp f g := (M.opensHom_comp (leOfHom f) (leOfHom g)).symm

variable {M} (a : M.OpensOver) (𝒰 : Set (Opens M))
  (hle : ∀ b ∈ Bridge.discOpensIn (IsDiscOpen M) 𝒰, b ≤ a)

include hle in
theorem monotone_chain {m : SimplexCategoryᵒᵖ}
    (t : (CategoryTheory.nerve (Bridge.discOpensIn (IsDiscOpen M) 𝒰)).obj m) :
    Monotone (Fin.lastCases (motive := fun _ ↦ M.OpensOver) a fun i ↦ (t.obj i).1) :=
  fun i j hij ↦ by
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_rfl
      | cast i => simpa using hle _ (t.obj i).2
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simpa using leOfHom (t.map (CategoryTheory.homOfLE (Fin.castSucc_le_castSucc_iff.1 hij)))

/-- A chain of discs followed by the element above them. -/
def chainUnder {m : SimplexCategoryᵒᵖ}
    (t : (CategoryTheory.nerve (Bridge.discOpensIn (IsDiscOpen M) 𝒰)).obj m) :
    ComposableArrows M.OpensOver (m.unop.len + 1) :=
  (monotone_chain a 𝒰 hle t).functor

theorem chainUnder_castSucc {m : SimplexCategoryᵒᵖ}
    (t : (CategoryTheory.nerve (Bridge.discOpensIn (IsDiscOpen M) 𝒰)).obj m)
    (i : Fin (m.unop.len + 1)) : (chainUnder a 𝒰 hle t).obj i.castSucc = (t.obj i).1 :=
  Fin.lastCases_castSucc (motive := fun _ ↦ M.OpensOver) i

theorem chainUnder_last {m : SimplexCategoryᵒᵖ}
    (t : (CategoryTheory.nerve (Bridge.discOpensIn (IsDiscOpen M) 𝒰)).obj m) :
    (chainUnder a 𝒰 hle t).obj (Fin.last _) = a :=
  Fin.lastCases_last (motive := fun _ ↦ M.OpensOver)

/-- The discs in the members as simplices of the slice over the surface at `a`. -/
def discsSlim : CategoryTheory.nerve (Bridge.discOpensIn (IsDiscOpen M) 𝒰) ⟶
    SSet.overVertex (nerveVertex (M.opensSurface a)) where
  app m := ↾fun t ↦ ⟨(CoherentNerve.ofNerve (Cat.{u} s)).app (op ⦋m.unop.len + 1⦌)
      (chainUnder a 𝒰 hle t ⋙ opensCat M),
    SSet.coneSlice.vertex_ext
      (congrArg (fun b ↦ toCat (M.opensSurface b)) (chainUnder_last a 𝒰 hle t))⟩
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (CoherentNerve.ofNerve (Cat.{u} s))
      (SSet.overVertex.extendLast g.unop).op (chainUnder a 𝒰 hle t ⋙ opensCat M))
    refine congrArg (fun c : ComposableArrows M.OpensOver (m'.unop.len + 1) ↦
      (CoherentNerve.ofNerve (Cat.{u} s)).app (op ⦋m'.unop.len + 1⦌) (c ⋙ opensCat M))
      (?_ : chainUnder a 𝒰 hle ((CategoryTheory.nerve _).map g t) =
        (CategoryTheory.nerve M.OpensOver).map (SSet.overVertex.extendLast g.unop).op
          (chainUnder a 𝒰 hle t))
    refine SSet.chain_ext fun i ↦ ?_
    show (chainUnder a 𝒰 hle _).obj i =
      (chainUnder a 𝒰 hle t).obj ((SSet.overVertex.extendLast g.unop).toOrderHom i)
    induction i using Fin.lastCases with
    | last => rw [SSet.overVertex.extendLast_last, chainUnder_last, chainUnder_last]
    | cast i =>
      rw [SSet.overVertex.extendLast_castSucc, chainUnder_castSucc, chainUnder_castSucc]
      rfl

theorem heq_constSimplex_opensHom {x x' y y' : M.OpensOver} (hx : x = x') (hy : y = y')
    (h : x ≤ y) (h' : x' ≤ y') (L : SimplexCategoryᵒᵖ) :
    CoherentNerve.constSimplex ((opensCat M).map (CategoryTheory.homOfLE h)) L ≍
      CoherentNerve.constSimplex ((opensCat M).map (CategoryTheory.homOfLE h')) L := by
  subst hx hy
  rfl

variable (hcov : ∀ S : Set M, S.Finite → S ⊆ (M.planePoints : Set M) →
  (∀ x ∈ S, ∀ W : Opens M, a = (ULift.up W : ULift.{u + 1} (Opens M)) → x ∈ W) →
    ∃ U ∈ 𝒰, S ⊆ (U : Set M))

theorem range_overMap_subset {x : M} (hx : x ∈ range (Hom.toContinuousMap (M.overMap a)))
    (W : Opens M) (hW : a = (ULift.up W : ULift.{u + 1} (Opens M))) : x ∈ W := by
  subst hW
  exact (range_overMap_opens M W).subset hx

theorem subset_range_overMap {V : Opens M} (h : (ULift.up V : ULift.{u + 1} (Opens M)) ≤ a) :
    (V : Set M) ⊆ range (Hom.toContinuousMap (M.overMap a)) := by
  rw [← range_overMap_opens M V, ← M.opensHom_comp_overMap h, Hom.toContinuousMap_comp,
    ContinuousMap.coe_comp]
  exact range_comp_subset_range _ _

include hle hcov in
/-- **Finality of the discs in a cover.** A colimit cylinder on the disks over the surface
restricts to a colimit cylinder on the discs in the members. -/
theorem isColimitCylinder_discsSlim {Y : SSet.{u + 1}} [SSet.Quasicategory Y]
    {κ : SSet.overVertex (nerveVertex (M.opensSurface a)) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hκ : SSet.ι₁ ≫ κ = SSet.const z)
    (h : SSet.IsColimitCylinder
      ((fullSlice (nerveVertex (M.opensSurface a)) IsDiskVertex).ι ▷ Δ[1] ≫ κ) z) :
    SSet.IsColimitCylinder (discsSlim a 𝒰 hle ▷ Δ[1] ≫ κ) z := by
  let N := M.opensSurface a
  let y := nerveVertex N
  let T : SSet.{u + 1} := CategoryTheory.nerve (Bridge.discOpensIn (IsDiscOpen M) 𝒰)
  let k : ∀ b : Bridge.discOpensIn (IsDiscOpen M) 𝒰, M.opensSurface b.1 ⟶ N :=
    fun b ↦ M.opensHom (hle _ b.2)
  let W : Bridge.discOpensIn (IsDiscOpen M) 𝒰 → Opens N := fun b ↦
    ⟨range (Hom.toContinuousMap (k b)), (Hom.isOpenEmbedding (k b)).isOpen_range⟩
  have hjinj := Hom.injective (M.overMap a)
  have hWimage : ∀ (b : Bridge.discOpensIn (IsDiscOpen M) 𝒰) (V : Opens M),
      b.1 = (ULift.up V : ULift.{u + 1} (Opens M)) →
        Hom.toContinuousMap (M.overMap a) '' (W b : Set N) = (V : Set M) := fun b V hb ↦ by
    show _ '' range (Hom.toContinuousMap (k b)) = _
    rw [← range_comp, ← ContinuousMap.coe_comp, ← Hom.toContinuousMap_comp,
      opensHom_comp_overMap]
    rw [hb, range_overMap_opens]
  have hord : ∀ b b', W b ≤ W b' ↔ b ≤ b' := fun b b' ↦ by
    obtain ⟨V, hV, -⟩ := b.2
    obtain ⟨V', hV', -⟩ := b'.2
    show (W b : Set N) ⊆ W b' ↔ b.1 ≤ b'.1
    rw [← image_subset_image_iff hjinj, hWimage b V hV, hWimage b' V' hV', hV, hV',
      WithTop.coe_le_coe]
    rfl
  have hdisc : ∀ b, ∃ (D₀ : Surface.{u} s) (g : D₀ ⟶ N),
      D₀.IsDiskUnion false ∧ range (Hom.toContinuousMap g) = (W b : Set N) := fun b ↦ by
    obtain ⟨V, hV, ⟨D₀, g, hD₀, hg⟩, -⟩ := b.2
    obtain ⟨g', hg'⟩ := exists_comp_eq_of_range_subset (M.overMap a) g
      (hg.trans_subset (subset_range_overMap a (hV ▸ hle _ b.2)))
    refine ⟨D₀, g', hD₀, hjinj.image_injective ?_⟩
    rw [hWimage b V hV, ← range_comp, ← ContinuousMap.coe_comp, ← Hom.toContinuousMap_comp,
      hg', hg]
  choose D₀ gD hD₀ hgD using hdisc
  have hdisc' : ∀ b, ∃ (D' : Surface.{u} s) (g : D' ⟶ N),
      D'.IsDiskUnion false ∧ (W b : Set N) ⊆ range (Hom.toContinuousMap g) :=
    fun b ↦ ⟨_, gD b, hD₀ b, (hgD b).ge⟩
  let 𝒱 : Set (Opens N) :=
    {U' | ∃ U ∈ 𝒰, Hom.toContinuousMap (M.overMap a) '' (U' : Set N) ⊆ (U : Set M)}
  have hcover := fun z' (hz : IsDiscImageVertex z') ↦
    isWeakEquivalence_snd_upPart_of_surjective (N := N) hord 𝒱 hdisc'
      (fun b ↦ by
        obtain ⟨V, hV, -, U, hU, hVU⟩ := b.2
        exact ⟨W b, ⟨U, hU, (hWimage b V hV).trans_subset hVU⟩, le_rfl⟩)
      (fun D' j hD' ⟨U', ⟨U, hU, hU'⟩, hj⟩ ↦ by
        let V : Opens M := ⟨range (Hom.toContinuousMap (j ≫ M.overMap a)),
          (Hom.isOpenEmbedding _).isOpen_range⟩
        have hV : (V : Set M) = Hom.toContinuousMap (M.overMap a) ''
            range (Hom.toContinuousMap j) := by
          rw [← range_comp, ← ContinuousMap.coe_comp, ← Hom.toContinuousMap_comp]
          rfl
        have hb : ((ULift.up V : ULift.{u + 1} (Opens M)) : M.OpensOver) ∈
            Bridge.discOpensIn (IsDiscOpen M) 𝒰 :=
          ⟨V, rfl, ⟨D', _, hD', rfl⟩, U, hU, hV.trans_subset ((image_mono hj).trans hU')⟩
        refine ⟨⟨_, hb⟩, hjinj.image_injective ?_⟩
        rw [hWimage ⟨_, hb⟩ V rfl, hV])
      (fun S hS hplane ↦ by
        obtain ⟨U, hU, hSU⟩ := hcov (Hom.toContinuousMap (M.overMap a) '' S) (hS.image _)
          (image_subset_iff.2 fun x hx ↦ by
            obtain ⟨f, p, hp⟩ := hplane x hx
            refine mem_planePoints_iff.2 ⟨f ≫ M.overMap a, p, ?_⟩
            rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, hp])
          fun x hx ↦ range_overMap_subset a (image_subset_range _ _ hx)
        exact ⟨⟨Hom.toContinuousMap (M.overMap a) ⁻¹' U,
          U.2.preimage (Hom.toContinuousMap (M.overMap a)).continuous⟩,
          ⟨U, hU, image_preimage_subset _ _⟩, fun x hx ↦ hSU ⟨x, hx, rfl⟩⟩) hz
  have hk : ∀ Q, SSet.ι₁ ≫ (fullSlice y Q).ι ▷ Δ[1] ≫ κ = SSet.const z := fun Q ↦ by
    rw [SSet.ι₁_comp_assoc, hκ, SSet.comp_const]
  have hQk : ∀ b : Bridge.discOpensIn (IsDiscOpen M) 𝒰,
      IsDiscImageVertex (nerveVertex (M.opensSurface b.1)) := fun b ↦ by
    obtain ⟨g', hg'⟩ := exists_comp_eq_of_range_subset (k b) (gD b) (hgD b).subset
    refine ⟨D₀ b, g', hD₀ b, fun x ↦ ?_⟩
    obtain ⟨p, hp⟩ : Hom.toContinuousMap (k b) x ∈ range (Hom.toContinuousMap (gD b)) :=
      (hgD b).ge ⟨x, rfl⟩
    refine ⟨p, Hom.injective (k b) ?_⟩
    exact (DFunLike.congr_fun ((Hom.toContinuousMap_comp g' (k b)).symm.trans
      (congrArg Hom.toContinuousMap hg')) p).trans hp
  have hW : Monotone W := fun b b' h ↦ (hord b b').2 h
  obtain ⟨hG₁, hQ₁, h₁⟩ := exists_isColimitCylinder_arrowsMap_iff hW (Q := IsDiskVertex) gD hgD hD₀
    (fun z' hz ↦ hcover z' hz.isDiscImageVertex)
    (k := (fullSlice y IsDiskVertex).ι ▷ Δ[1] ≫ κ) (z := z) (hk _)
  obtain ⟨hG₂, hQ₂, h₂⟩ := exists_isColimitCylinder_arrowsMap_iff hW (Q := IsDiscImageVertex) gD hgD
    (fun b ↦ IsDiskVertex.isDiscImageVertex (z := nerveVertex (D₀ b)) (hD₀ b)) hcover
    (k := (fullSlice y IsDiscImageVertex).ι ▷ Δ[1] ≫ κ) (z := z) (hk _)
  obtain ⟨hG₃, hQ₃, h₃⟩ := exists_isColimitCylinder_arrowsMap_iff hW (Q := IsDiscImageVertex) k
    (fun _ ↦ rfl) hQk hcover (k := (fullSlice y IsDiscImageVertex).ι ▷ Δ[1] ≫ κ) (z := z) (hk _)
  have e₁₂ : arrowsMap hG₂ hQ₂ ≫ (fullSlice y IsDiscImageVertex).ι =
      arrowsMap hG₁ hQ₁ ≫ (fullSlice y IsDiskVertex).ι := rfl
  have e₃ : arrowsMap hG₃ hQ₃ ≫ (fullSlice y IsDiscImageVertex).ι = discsSlim a 𝒰 hle := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      (SSet.coneSlice.eq_arrowChain (hG₃.isArrowChain t)
        (σ := (discsSlim a 𝒰 hle).app m t) (fun i ↦ ?_) fun i L p ↦ ?_).symm
    · exact congrArg (fun b ↦ toCat (M.opensSurface b)) (chainUnder_castSucc a 𝒰 hle t i)
    · refine (SSet.coneSlice.leg_heq _ p).trans ((heq_of_eq
        (SSet.coneSlice.value_ofNerve _ p)).trans ?_)
      exact heq_constSimplex_opensHom (chainUnder_castSucc a 𝒰 hle t i)
        (chainUnder_last a 𝒰 hle t)
        (leOfHom ((chainUnder a 𝒰 hle t).map (CategoryTheory.homOfLE (Fin.le_last _))))
        (hle _ (t.obj i).2) L
  rw [← e₃, comp_whiskerRight_assoc, h₃, ← h₂, ← comp_whiskerRight_assoc, e₁₂,
    comp_whiskerRight_assoc, h₁]
  exact h

end FactorizationHomology.Surface

end
