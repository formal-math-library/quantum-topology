/-
Selecting intervals of families of oriented bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Groupoid
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedFamilies

/-!
# The groupoids of oriented bordisms of all levels

The selection of intervals cuts a family of bordisms down to its part over the selected intervals.
An isomorphism of families keeps these parts, so the simplicial groupoids of oriented bordisms of
all levels form a functor.

## Main definitions

* `HigherBord.orientedGroupoid n d`: the simplicial groupoids of oriented bordisms of all levels.
* `HigherBord.orientedNerve n d`: their nerves, which consist of the chains of isomorphisms.
* `HigherBord.PBordStr.toOrientedNerve hω`: the orientations of the bordisms with a structure for a
  universal orientation.
-/

open CategoryTheory Opposite Simplicial Set

namespace HigherBord

variable {r n d l m N N' : ℕ} {k k' k'' : Fin d → ℕ} {ν Y : Type}

section Part

variable (σ : PBordSimplex r n d k l) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- The vertical tangent spaces of the part of a family over selected intervals. -/
theorem PBordSimplex.verticalSpace_reindex {x : Total r d l} (hx : x ∈ (σ.reindex g).M) :
    verticalSpace (σ.reindex g).M x = verticalSpace σ.M x :=
  verticalSpace_inter_box σ.M _ hx.2

/-- A tuple of vertical vectors of the part of a family over selected intervals. -/
def PBordSimplex.partTuple (q : verticalTuples ν (σ.reindex g).M) : verticalTuples ν σ.M :=
  ⟨q.1, q.2.1.1, fun a => σ.verticalSpace_reindex g q.2.1 ▸ q.2.2 a⟩

variable {σ}

/-- The restriction of a smooth function to the part over selected intervals. -/
theorem IsSmoothAlong.reindex {h : Total r d l → ℝ}
    {h' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ} (hh : IsSmoothAlong σ.M h h') :
    IsSmoothAlong (σ.reindex g).M h h' := fun x hx => by
  obtain ⟨G, hG, hGx⟩ := hh x hx.1
  exact ⟨G, hG, hGx.mono fun e he y hy hye => ⟨(he y hy.1 hye).1, fun v hv =>
    (he y hy.1 hye).2 v (σ.verticalSpace_reindex g hy ▸ hv)⟩⟩

namespace IsReembedding

variable {φ : Total r d l → PointInf d} {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}

/-- The restriction of a reembedding to the part over selected intervals. -/
theorem reindex (h : IsReembedding σ φ φ') : IsReembedding (σ.reindex g) φ φ' where
  smooth_fst i := (h.smooth_fst i).reindex g
  smooth_snd a := (h.smooth_snd a).reindex g
  finite := by
    obtain ⟨N, hN⟩ := h.finite
    exact ⟨N, fun i hi x hx => ⟨(hN i hi x hx.1).1, fun v hv =>
      (hN i hi x hx.1).2 v (σ.verticalSpace_reindex g hx ▸ hv)⟩⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    exact ⟨C, fun x hx => hC x hx.1⟩
  injective x hx y hy := h.injective x hx.1 y hy.1
  immersive x hx v hv := h.immersive x hx.1 v (σ.verticalSpace_reindex g hx ▸ hv)
  cut a j x hx h₁ h₂ b hb := ⟨(h.cut a (g a j) x hx.1 h₁ h₂ b hb).1, fun v hv =>
    (h.cut a (g a j) x hx.1 h₁ h₂ b hb).2 v (σ.verticalSpace_reindex g hx ▸ hv)⟩
  below a j x hx := h.below a (g a j) x hx.1
  above a j x hx := h.above a (g a j) x hx.1

/-- A reembedding keeps the part over selected intervals. -/
theorem mem_boxFamily_iff (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) :
    ((φ x).2, x.2.2) ∈ boxFamily (fun i => (σ.I i).reindex (g i)) ↔
      x.2 ∈ boxFamily fun i => (σ.I i).reindex (g i) := by
  refine forall_congr' fun a => and_congr ?_ ?_
  · change (σ.I a).a (g a 0) x.2.2 < (φ x).2 a ↔ (σ.I a).a (g a 0) x.2.2 < x.2.1 a
    refine ⟨fun h' => not_le.1 fun h₁ => ?_, fun h' => ?_⟩
    · rcases h₁.lt_or_eq with h₁ | h₁
      · exact lt_asymm h' (h.below a _ x hx h₁)
      · exact h'.ne (h₁.symm.trans (h.cut a _ x hx h₁.ge
          (h₁.le.trans ((σ.I a).lt _ _).le) a le_rfl).1.symm)
    · rcases le_or_gt (x.2.1 a) ((σ.I a).b (g a 0) x.2.2) with h₁ | h₁
      · exact h'.trans_eq (h.cut a _ x hx h'.le h₁ a le_rfl).1.symm
      · exact ((σ.I a).lt _ _).trans (h.above a _ x hx h₁)
  · change (φ x).2 a < (σ.I a).b (g a (Fin.last _)) x.2.2 ↔
      x.2.1 a < (σ.I a).b (g a (Fin.last _)) x.2.2
    refine ⟨fun h' => not_le.1 fun h₁ => ?_, fun h' => ?_⟩
    · rcases h₁.lt_or_eq with h₁ | h₁
      · exact lt_asymm h' (h.above a _ x hx h₁)
      · exact h'.ne ((h.cut a _ x hx (((σ.I a).lt _ _).le.trans h₁.le) h₁.ge a le_rfl).1.trans
          h₁.symm)
    · rcases lt_or_ge (x.2.1 a) ((σ.I a).a (g a (Fin.last _)) x.2.2) with h₁ | h₁
      · exact (h.below a _ x hx h₁).trans ((σ.I a).lt _ _)
      · exact (h.cut a _ x hx h₁ h'.le a le_rfl).1.trans_lt h'

end IsReembedding

/-- The graph of the restriction of a chain of isomorphisms to the parts over selected intervals is
the part of the graph over these intervals, for each of the members. -/
theorem chainGraph_partTuple {φ : Fin (N + 1) → Total r d l → PointInf d}
    {φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}
    (hφ : ∀ i, IsReembedding σ (φ i) (φ' i)) (f : verticalTuples ν σ.M → Y) (i : Fin (N + 1)) :
    chainGraph φ φ' (fun q => f (σ.partTuple g q)) = chainGraph φ φ' f ∩
      {z | ((z.1.1 i).1.2, z.1.2) ∈ boxFamily fun a => (σ.I a).reindex (g a)} := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨σ.partTuple g q, rfl⟩, ((hφ i).mem_boxFamily_iff g q.2.1.1).2 q.2.1.2⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    have hM : q.1.1 ∈ (σ.reindex g).M := ⟨q.2.1, ((hφ i).mem_boxFamily_iff g q.2.1).1 hq⟩
    exact ⟨⟨q.1, hM, fun a => (σ.verticalSpace_reindex g hM).symm ▸ q.2.2 a⟩, rfl⟩

/-- The part over selected intervals of a family of oriented bordisms. -/
theorem mem_orientedKind_reindex {f : verticalTuples (Fin n) σ.M → SignType}
    (hf : (orientedKind n k).Mem σ f) :
    (orientedKind n k').Mem (σ.reindex g) fun q => f (σ.partTuple g q) :=
  ⟨fun x => (hf.1 ⟨x, x.2.1⟩).comp (LinearEquiv.ofEq _ _ (σ.verticalSpace_reindex g x.2)),
    fun s hs => (hf.2 s hs).preimage (continuous_subtype_val.subtype_mk _)⟩

end Part

namespace FamilyKind

variable (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

namespace Chain

/-- The parts over selected intervals of the members of a chain of isomorphisms of families of
oriented bordisms. -/
def reindex (p : (orientedKind n k).Chain N l) : (orientedKind n k').Chain N l :=
  ⟨(fun a => (p.1.1 a).reindex (g a), p.1.2 ∩
    {z | ((z.1.1 0).1.2, z.1.2) ∈ boxFamily fun a => (p.1.1 a).reindex (g a)}), by
    obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
    refine ⟨r, σ.reindex g, _, φ, φ', mem_orientedKind_reindex g hf, fun i => (hφ i).reindex g,
      funext fun a => congrArg (fun I => (I a).reindex (g a)) hI, ?_⟩
    rw [chainGraph_partTuple g hφ f 0, hG, hI]⟩

variable {g}

/-- Every member of a chain of isomorphisms gives the same part over selected intervals. -/
theorem mem_reindex {p : (orientedKind n k).Chain N l} (i : Fin (N + 1))
    {z : ChainPoint (Fin n) SignType d N l} : z ∈ (p.reindex g).1.2 ↔
      z ∈ p.1.2 ∧ ((z.1.1 i).1.2, z.1.2) ∈ boxFamily fun a => (p.1.1 a).reindex (g a) := by
  obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
  change z ∈ p.1.2 ∩ {z | ((z.1.1 0).1.2, z.1.2) ∈ boxFamily fun a => (p.1.1 a).reindex (g a)} ↔
    z ∈ p.1.2 ∩ {z | ((z.1.1 i).1.2, z.1.2) ∈ boxFamily fun a => (p.1.1 a).reindex (g a)}
  rw [← hG, ← hI, ← chainGraph_partTuple g hφ f 0, ← chainGraph_partTuple g hφ f i]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : (orientedKind n k).Chain N l) : p.reindex (fun _ => OrderHom.id) = p := by
  refine Subtype.ext (Prod.ext rfl (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩))
  obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
  rw [← hG] at h
  obtain ⟨q, rfl⟩ := h
  rw [← hI]
  exact ((hφ 0).mem_boxFamily_iff (fun _ => OrderHom.id) q.2.1).2 (σ.subset_box _ q.2.1)

/-- Selecting intervals in two steps. -/
theorem reindex_comp (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : (orientedKind n k).Chain N l) :
    (p.reindex g).reindex h = p.reindex fun i => (g i).comp (h i) :=
  Subtype.ext (Prod.ext rfl (Set.ext fun _ => ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz =>
    ⟨⟨hz.1, boxFamily_reindex_subset (fun a => (p.1.1 a).reindex (g a)) h hz.2⟩, hz.2⟩⟩))

/-- The selection of intervals of a chain pulled back to another simplex. -/
theorem spatial_reindex (e : Fin (m + 1) → Fin (l + 1)) (p : (orientedKind n k).Chain N l) :
    (p.spatial e).reindex g = (p.reindex g).spatial e :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The selection of intervals of some of the members. -/
theorem reindex_pull (p : (orientedKind n k).Chain N l) (α : Fin (N' + 1) → Fin (N + 1)) :
    (p.pull α).reindex g = (p.reindex g).pull α := by
  refine Subtype.ext (Prod.ext rfl (Set.ext fun z => ⟨?_, fun hz => ?_⟩))
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨w, (mem_reindex (α 0)).2 ⟨hw, hz⟩, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨⟨w, hw.1, rfl⟩, ((mem_reindex (α 0)).1 hw).2⟩

/-- The selection of intervals of a composite. -/
theorem reindex_compGraph (c c' : (orientedKind n k).Chain 1 l) (h : c.member 1 = c'.member 0) :
    ((c.comp c' h).reindex g).1.2 = compGraph (c.reindex g) (c'.reindex g) := by
  obtain ⟨q, rfl, rfl⟩ := exists_pair c c' h
  rw [comp_pull, reindex_pull, reindex_pull, reindex_pull, compGraph_pull]

end Chain

/-- The selection of intervals, on the groupoid of families of oriented bordisms. -/
def Families.reindex (l : ℕ) : (orientedKind n k).Families l ⥤ (orientedKind n k').Families l where
  obj p := Chain.reindex g p
  map {p q} c := ⟨c.1.reindex g, by
    obtain ⟨c, rfl, rfl⟩ := c
    exact ⟨(c.reindex_pull _).symm, (c.reindex_pull _).symm⟩⟩
  map_id p := Subtype.ext (Chain.reindex_pull p _)
  map_comp c c' := Subtype.ext (Subtype.ext (Prod.ext rfl
    (Chain.reindex_compGraph c.1 c'.1 (c.2.2.trans c'.2.1.symm))))

namespace Families

theorem reindex_id (l : ℕ) :
    reindex (fun _ => OrderHom.id) l = 𝟭 ((orientedKind n k).Families l) :=
  functor_ext fun c => Chain.reindex_id c.1

theorem reindex_comp (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (l : ℕ) :
    (reindex (fun i => (g i).comp (h i)) l : (orientedKind n k).Families l ⥤ _) =
      reindex g l ⋙ reindex h l :=
  functor_ext fun c => (Chain.reindex_comp g h c.1).symm

theorem pullback_reindex (e : Fin (m + 1) → Fin (l + 1)) :
    pullback (orientedKind n k) e ⋙ reindex g m = reindex g l ⋙ pullback (orientedKind n k') e :=
  functor_ext fun c => Chain.spatial_reindex e c.1

end Families

end FamilyKind

/-- **The simplicial groupoids of oriented bordisms** of all levels. -/
def orientedGroupoid (n d : ℕ) :
    (Fin d → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj K := (orientedKind n fun i => (K.unop i).len).groupoid
  map g :=
    { app _ := (FamilyKind.Families.reindex (fun i => (g.unop i).toOrderHom) _).toCatHom
      naturality _ _ e :=
        congrArg Functor.toCatHom (FamilyKind.Families.pullback_reindex _ e.unop.toOrderHom) }
  map_id _ := NatTrans.ext (funext fun l =>
    congrArg Functor.toCatHom (FamilyKind.Families.reindex_id l.unop.len))
  map_comp g h := NatTrans.ext (funext fun l =>
    congrArg Functor.toCatHom (FamilyKind.Families.reindex_comp
      (fun i => (g.unop i).toOrderHom) (fun i => (h.unop i).toOrderHom) l.unop.len))

/-- The nerves of the simplicial groupoids of oriented bordisms of all levels. -/
def orientedNerve (n d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj K := (orientedKind n fun i => (K.unop i).len).nerve
  map g :=
    { app N :=
        { app l := TypeCat.ofHom (FamilyKind.Chain.reindex fun i => (g.unop i).toOrderHom)
          naturality l m e := by
            ext p : 3
            exact FamilyKind.Chain.spatial_reindex e.unop.toOrderHom p }
      naturality N N' α := by
        ext l p : 4
        exact FamilyKind.Chain.reindex_pull p α.unop.toOrderHom }
  map_id K := by
    ext N l p : 6
    exact FamilyKind.Chain.reindex_id p
  map_comp g h := by
    ext N l p : 6
    exact (FamilyKind.Chain.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

/-- The nerves of the simplicial groupoids consist of the chains of isomorphisms. -/
noncomputable def orientedNerveIso (n d : ℕ) : orientedNerve n d ⋙ flipFunctor _ _ _ ≅
    orientedGroupoid n d ⋙ (Functor.whiskeringRight _ _ _).obj nerveFunctor :=
  NatIso.ofComponents (fun K => (orientedKind n fun i => (K.unop i).len).nerveIso) fun g => by
    ext l N p : 6
    exact FamilyKind.Families.functor_ext fun _ => (FamilyKind.Chain.reindex_pull p _).symm

section Map

open Bundle

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] {ω : ∀ x, (Fin n → E x) → SignType}

/-- The orientation of the part over selected intervals. -/
theorem StableStrSimplex.toOriented_reindex (hω : IsUniversalOrientation ω)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrSimplex (EuclideanSpace ℝ (Fin n)) E n d k l) :
    toOriented hω (p.reindex g) = (toOriented hω p).reindex g := by
  refine Subtype.ext (Prod.ext rfl (Set.ext fun z => ⟨?_, ?_⟩))
  · rintro ⟨x, e, he, h₀, h⟩
    exact ⟨⟨x, e, he, h₀.1, fun i => (h i).1⟩, h₀.2⟩
  · rintro ⟨⟨x, e, he, h₀, h⟩, hz⟩
    exact ⟨x, e, he, ⟨h₀, hz⟩, fun i => ⟨h i, hz⟩⟩

/-- The orientations of the bordisms with a structure for a universal orientation, on all levels. -/
noncomputable def PBordStr.toOrientedNerve (hω : IsUniversalOrientation ω) (d : ℕ) :
    PBordStr (EuclideanSpace ℝ (Fin n)) E n d ⟶
      orientedNerve n d ⋙ (evaluation _ _).obj (op ⦋0⦌) where
  app K := toOriented hω K
  naturality K K' g := by
    ext l p : 4
    exact StableStrSimplex.toOriented_reindex hω (fun i => (g.unop i).toOrderHom) p

end Map

end HigherBord
