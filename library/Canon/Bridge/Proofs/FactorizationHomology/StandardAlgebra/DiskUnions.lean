import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.DiskNerve
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceSum
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SingularPaths

/-!
# CoCartesian edges of the disks and components

* `FactorizationHomology.Bridge.IsFibreBijective`: a morphism of families of sets that exhibits
  every member of the target as the disjoint union of the members sent to it;
* `isFibreBijective_tagMap`: the morphism of a coCartesian edge of the disks is one.
-/

universe w

open CategoryTheory Set Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

/-! ### Morphisms of families of sets with bijective fibres -/

section FibreBijective

variable {X Y Z : CompFam.{w}}

/-- An element of a member goes to an element of a member. -/
def Sends (f : X ⟶ Y) (x : Σ i, X.comp i) (y : Σ j, Y.comp j) : Prop :=
  ∃ h : f.index x.1 = some y.1, f.map x.1 y.1 h x.2 = y.2

/-- Every element of the target comes from exactly one element of the source. -/
def IsFibreBijective (f : X ⟶ Y) : Prop :=
  ∀ y, ∃! x, Sends f x y

theorem Sends.unique {f : X ⟶ Y} {x : Σ i, X.comp i} {y y' : Σ j, Y.comp j} (h : Sends f x y)
    (h' : Sends f x y') : y = y' := by
  obtain ⟨j, b⟩ := y
  obtain ⟨j', b'⟩ := y'
  obtain ⟨(h : f.index x.1 = some j), hb⟩ := h
  obtain ⟨(h' : f.index x.1 = some j'), hb'⟩ := h'
  obtain rfl : j = j' := Option.some_injective _ (h.symm.trans h')
  exact congrArg (Sigma.mk j) (hb.symm.trans hb')

theorem sends_comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : Σ i, X.comp i} {z : Σ l, Z.comp l} :
    Sends (f ≫ g) x z ↔ ∃ y, Sends f x y ∧ Sends g y z := by
  constructor
  · rintro ⟨h, hx⟩
    obtain ⟨j, hj, hj'⟩ := CompFam.Hom.exists_of_bind_eq_some h
    exact ⟨⟨j, f.map x.1 j hj x.2⟩, ⟨hj, rfl⟩, hj',
      (CompFam.Hom.comp_map f g h hj hj' x.2).symm.trans hx⟩
  · rintro ⟨y, ⟨hf, hy⟩, hg, hz⟩
    have h : (f.comp g).index x.1 = some z.1 := by
      change (f.index x.1).bind g.index = _
      rw [hf]
      exact hg
    exact ⟨h, (CompFam.Hom.comp_map f g h hf hg x.2).trans ((congrArg _ hy).trans hz)⟩

theorem sends_id {x y : Σ i, X.comp i} : Sends (𝟙 X) x y ↔ x = y := by
  refine ⟨fun h => Sends.unique (f := 𝟙 X) (x := x) ⟨rfl, rfl⟩ h, ?_⟩
  rintro rfl
  exact ⟨rfl, rfl⟩

theorem IsFibreBijective.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsFibreBijective f)
    (hg : IsFibreBijective g) : IsFibreBijective (f ≫ g) := fun z => by
  obtain ⟨y, hy, huy⟩ := hg z
  obtain ⟨x, hx, hux⟩ := hf y
  refine ⟨x, sends_comp.2 ⟨y, hx, hy⟩, fun x' hx' => ?_⟩
  obtain ⟨y', hy', hz'⟩ := sends_comp.1 hx'
  exact hux x' (huy y' hz' ▸ hy')

theorem isFibreBijective_of_inverse {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (h' : g ≫ f = 𝟙 Y) : IsFibreBijective f := fun y => by
  obtain ⟨x, hgx, hfx⟩ := sends_comp.1 (h' ▸ sends_id.2 rfl : Sends (g ≫ f) y y)
  refine ⟨x, hfx, fun x' hx' => ?_⟩
  obtain ⟨y', hy', hgy'⟩ := sends_comp.1 (h ▸ sends_id.2 rfl : Sends (f ≫ g) x' x')
  obtain rfl : y = y' := hx'.unique hy'
  exact hgy'.unique hgx

theorem IsFibreBijective.bijective_map {f : X ⟶ Y} (hf : IsFibreBijective f) (j : Fin Y.card) :
    Function.Bijective fun p : Σ i : {i // f.index i = some j}, X.comp i.1 =>
      f.map p.1.1 j p.1.2 p.2 := by
  refine ⟨fun p p' hp => ?_, fun y => ?_⟩
  · have h := (hf ⟨j, f.map p.1.1 j p.1.2 p.2⟩).unique (y₁ := ⟨p.1.1, p.2⟩) (y₂ := ⟨p'.1.1, p'.2⟩)
      ⟨p.1.2, rfl⟩ ⟨p'.1.2, hp.symm⟩
    obtain ⟨⟨i, hi⟩, a⟩ := p
    obtain ⟨⟨i', hi'⟩, a'⟩ := p'
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq ha
    rfl
  · obtain ⟨x, ⟨hx, hxy⟩, -⟩ := hf ⟨j, y⟩
    exact ⟨⟨⟨x.1, hx⟩, x.2⟩, hxy⟩

theorem isFibreBijective_of_bijective {f : X ⟶ Y}
    (h : ∀ j, Function.Bijective fun p : Σ i : {i // f.index i = some j}, X.comp i.1 =>
      f.map p.1.1 j p.1.2 p.2) : IsFibreBijective f := fun y => by
  obtain ⟨p, hp⟩ := (h y.1).2 y.2
  refine ⟨⟨p.1.1, p.2⟩, ⟨p.1.2, hp⟩, fun x ⟨hx, hxy⟩ => ?_⟩
  obtain rfl : p = ⟨⟨x.1, hx⟩, x.2⟩ := (h y.1).1 (hp.trans hxy.symm)
  rfl

end FibreBijective

/-! ### Disjoint unions of unions of planes -/

/-- The planes of a disjoint union are the planes of the parts. -/
theorem bijective_index_of_isDisjointUnion {ι : Type} [Finite ι] {M : ι → Surface.{w} false}
    {S : Surface.{w} false} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion (Surface.forget.{w} false) M S inc) (c : ∀ i, DiskCover (M i))
    (c' : DiskCover S) :
    Function.Bijective fun p : Σ i, Fin (c i).card => (c p.1).index c' (inc p.1) p.2 := by
  obtain ⟨hinj, hdisj, hcover, -, -⟩ := h
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin (Σ i, Fin (c i).card)
  let emb : (Σ i, Fin (c i).card) → (Surface.plane.{w} false ⟶ S) :=
    fun p => (c p.1).emb p.2 ≫ inc p.1
  have hval : ∀ (p : Σ i, Fin (c i).card) (z : Surface.plane.{w} false),
      Surface.Hom.toContinuousMap (emb p) z =
        Surface.Hom.toContinuousMap (inc p.1) (Surface.Hom.toContinuousMap ((c p.1).emb p.2) z) :=
    fun _ _ => rfl
  have heq : ∀ {p q : Σ i, Fin (c i).card} {z z' : Surface.plane.{w} false},
      Surface.Hom.toContinuousMap (emb p) z = Surface.Hom.toContinuousMap (emb q) z' →
        p = q := fun {p q z z'} hpq => by
    rw [hval, hval] at hpq
    obtain ⟨i, a⟩ := p
    obtain ⟨i', a'⟩ := q
    by_cases hi : i = i'
    · subst hi
      exact congrArg (Sigma.mk i) ((c i).eq_of_eq (hinj i hpq)).1
    · exact absurd hpq ((hdisj hi).ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
  let c₁ : DiskCover S :=
    { card := Fintype.card (Σ i, Fin (c i).card)
      emb := fun a => emb (e.symm a)
      disjoint := fun a a' ha => Set.disjoint_left.2 fun _ ⟨z, hz⟩ ⟨z', hz'⟩ =>
        ha (e.symm.injective (heq (hz.trans hz'.symm)))
      cover := eq_univ_of_forall fun x => by
        obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
        obtain ⟨a, z, rfl⟩ := (c i).exists_eq y
        exact mem_iUnion.2 ⟨e ⟨i, a⟩, z, by
          rw [Equiv.symm_apply_apply]
          rfl⟩ }
  have key : (fun p : Σ i, Fin (c i).card => (c p.1).index c' (inc p.1) p.2) =
      c₁.index c' (𝟙 S) ∘ e := funext fun p => by
    refine ((c₁.index_eq_iff c' (𝟙 S) (e p) _).2 ?_).symm
    have h := ((c p.1).index_eq_iff c' (inc p.1) p.2 _).1 rfl
    rw [Category.comp_id]
    change Surface.Hom.toContinuousMap (emb (e.symm (e p))) _ ∈ _
    rw [Equiv.symm_apply_apply]
    exact h
  have h₁ : ∀ c₁ c₂ : DiskCover S,
      Function.LeftInverse (c₂.index c₁ (𝟙 S)) (c₁.index c₂ (𝟙 S)) := fun c₁ c₂ a => by
    have := congrFun (c₁.index_comp c₂ c₁ (𝟙 S) (𝟙 S)) a
    rw [Category.comp_id, DiskCover.index_id] at this
    exact this.symm
  rw [key]
  exact Function.Bijective.comp ⟨(h₁ c₁ c').injective, (h₁ c' c₁).surjective⟩ e.bijective

/-- There is an empty union of planes. -/
theorem exists_empty_diskUnion :
    ∃ S₀ : Surface.{w} false, S₀.IsDiskUnion false ∧ IsEmpty ((Surface.forget false).obj S₀) ∧
      ∀ Z : Surface.{w} false, Nonempty (Unique (S₀ ⟶ Z)) :=
  ⟨(Surface.plane.{w} false).restrict ⊥,
    have := Surface.isEmpty_restrict_bot (Surface.plane.{w} false)
    Surface.IsDiskUnion.of_isEmpty false _, Surface.isEmpty_restrict_bot _,
    fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩

/-- Two unions of planes have a disjoint union. -/
theorem exists_sum_diskUnion (A B : Surface.{w} false) (hA : A.IsDiskUnion false)
    (hB : B.IsDiskUnion false) :
    ∃ (S : Surface.{w} false) (inl : A ⟶ S) (inr : B ⟶ S), S.IsDiskUnion false ∧
      IsBinaryDisjointUnion (Surface.forget false) A B S inl inr :=
  let ⟨S, inl, inr, hl, hr, h⟩ := Surface.exists_isBinaryDisjointUnion A B
  ⟨S, inl, inr, hA.of_isBinaryDisjointUnion hB hl hr h, h⟩

/-! ### CoCartesian edges -/

theorem joined_of_edge {X : TopCat.{w}} (s : (TopCat.toSSet.obj X) _⦋1⦌) {a b : X}
    (ha : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 s) = a)
    (hb : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 s) = b) : Joined a b := by
  have h₁ : singularVertex s 0 = a := by
    rw [← ha]
    change TopCat.toSSetObj₀Equiv _ = TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).map _ s)
    rw [SimplexCategory.δ_one_eq_const]
  have h₀ : singularVertex s 1 = b := by
    rw [← hb]
    change TopCat.toSSetObj₀Equiv _ = TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).map _ s)
    rw [SimplexCategory.δ_zero_eq_const]
  exact ⟨(edgeOfSimplex s 0 1).cast h₁.symm h₀.symm⟩

/-- A morphism of families of unions of planes whose edge is coCartesian among the disks has
bijective fibres of planes. -/
theorem isFibreBijective_compMap {X Y : PlaneFam.{w}} (F : X.1 ⟶ Y.1)
    (hF : edge F ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌))
    (he : IsCoCartesianEdge ((Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2)
      (⟨edge F, hF⟩ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌)) :
    IsFibreBijective (compMap F) := by
  choose S inc hS hY using fun j : Fin Y.1.1 =>
    exists_isDisjointUnion (U := Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) (Surface.IsDiskUnion false) exists_empty_diskUnion
      exists_sum_diskUnion {i : Fin X.1.1 // Fam.Hom.index F i = some j} (fun i => X.1.2 i)
      fun i => X.2 i
  let P : PlaneFam.{w} := ⟨Fam.ofFn _ _ S, hS⟩
  have key : ∀ G : Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false),
      G = X.1 ∨ G = P.1 →
      ∀ j, (G.2 j).IsDiskUnion false := by
    rintro G (rfl | rfl) j
    · exact X.2 j
    · exact hS j
  let u : X.1 ⟶ P.1 := Fam.pushHom X.1 (Fam.Hom.index F) S inc hY
  have hmem : edge u ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌) :=
    fun v => key _ (family_map_edge _ v)
  obtain ⟨g, g', γ₁, γ₂, hg, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (Fam.indexFunctor (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))
      (Fam.isConstantOnEdges_indexFunctor _ _) (proj _ _) (fun _ _ => rfl) _ u
      (Fam.isStrictlyCoCartesian_pushHom X.1 _ S inc hY) F (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _)
      ((Category.comp_id _).trans (Fam.index_pushHom X.1 _ S inc hY)) hmem hF he
  have hinv : ∀ {Z : PlaneFam.{w}} (h : Z.1 ⟶ Z.1)
      (γ : (SimplicialCategory.sHom Z.1 Z.1) _⦋1⦌),
      (SimplicialCategory.sHom Z.1 Z.1).δ 1 γ = SimplicialCategory.homEquiv' Z.1 Z.1 (𝟙 Z.1) →
      (SimplicialCategory.sHom Z.1 Z.1).δ 0 γ = SimplicialCategory.homEquiv' Z.1 Z.1 h →
      compMap h = 𝟙 (compOf Z) := fun {Z} h γ e1 e0 => by
    refine (compMap_eq_of_joined (X := Z) (Y := Z) (joined_of_edge γ ?_ ?_)).symm.trans
      (compMap_id Z)
    · rw [← Fam.homEquiv'_symm_eq]
      exact (congrArg _ e1).trans (Equiv.symm_apply_apply _ _)
    · rw [← Fam.homEquiv'_symm_eq]
      exact (congrArg _ e0).trans (Equiv.symm_apply_apply _ _)
  have hu : IsFibreBijective (compMap u) := isFibreBijective_of_bijective fun j => by
    have hb := bijective_index_of_isDisjointUnion (hY j) (fun i => memberCover X i.1)
      (memberCover P j)
    have hidx : ∀ i, Fam.Hom.index u i = Fam.Hom.index F i :=
      congrFun (Fam.index_pushHom X.1 _ S inc hY)
    have hslot : ∀ (i : Fin X.1.1) (h : Fam.Hom.index u i = some j),
        slot u h = inc j ⟨i, (hidx i).symm.trans h⟩ := fun i h =>
      slot_eq _ _ (Fam.pushHom_apply_of_eq_some X.1 _ S inc hY ((hidx i).symm.trans h))
    let e : (Σ i : {i // (compMap u).index i = some j}, (compOf X).comp i.1) ≃
        Σ i : {i // Fam.Hom.index F i = some j}, Fin (memberCover X i.1).card :=
      Equiv.sigmaCongr (Equiv.subtypeEquivRight fun i => by
        change Fam.Hom.index u i = some j ↔ _
        rw [hidx i]) fun _ => Equiv.ulift
    refine (congrArg Function.Bijective (funext fun p => ULift.ext _ _ ?_)).mpr
      (Equiv.ulift.symm.bijective.comp (hb.comp e.bijective))
    exact congrArg (fun f => (memberCover X p.1.1).index (memberCover P j) f p.2.down)
      (hslot p.1.1 p.1.2)
  rw [← hg, compMap_comp]
  exact hu.comp (isFibreBijective_of_inverse (g := compMap g')
    ((compMap_comp g g').symm.trans (hinv _ γ₁ h₁ h₁'))
    ((compMap_comp g' g).symm.trans (hinv _ γ₂ h₂ h₂')))

theorem isFibreBijective_tagMap {X Y : PlaneFam.{w}} (F : X.1 ⟶ Y.1)
    (hF : edge F ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌))
    (he : IsCoCartesianEdge ((Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2)
      (⟨edge F, hF⟩ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌)) :
    IsFibreBijective (tagMap F).hom :=
  (isFibreBijective_of_inverse (tagIso X).hom_inv_id (tagIso X).inv_hom_id).comp
    ((isFibreBijective_compMap F hF he).comp
      (isFibreBijective_of_inverse (tagIso Y).inv_hom_id (tagIso Y).hom_inv_id))

end FactorizationHomology.Bridge

end
