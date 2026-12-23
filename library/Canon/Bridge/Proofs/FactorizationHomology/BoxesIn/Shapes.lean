import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.ChainFibre
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.KeptFlags
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxesIn

/-!
# Chains of disjoint boxes over their shapes

A chain of families of disjoint boxes has a chain of maps of finite sets as shape. The chains over a
shape whose boxes belong to one member of a family of sets of boxes, with the renumberings that keep
the flats which the boxes meet, are the order of flags of the forest of the shape.

## Main definitions

* `FactorizationHomology.BoxTuple.keepsFlats`: the renumberings that keep flats.
* `FactorizationHomology.BoxesInOne`: the families of disjoint boxes in one member.
* `FactorizationHomology.BoxesInOne.toFibre`: flags as chains over a shape.

## Main results

* `FactorizationHomology.BoxesInOne.liftsIsosIn_shapeFunctor`
* `FactorizationHomology.BoxesInOne.isEquivalence_toFibre`
-/

open CategoryTheory Set InfinityCat
open Canon (ChainLevel)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n)))

/-- The renumberings of families of boxes that keep the flats which the boxes meet. -/
def BoxTuple.keepsFlats : MorphismProperty (BoxTuple n) :=
  fun s t f => BoxTuple.reindexing f ∧ ∀ a b, f.1 a = some b → ∀ T ∈ 𝒯,
    (t.box b).Meets S T → (s.box a).Meets S T

instance : (BoxTuple.keepsFlats S 𝒯).IsMultiplicative where
  id_mem s := ⟨MorphismProperty.id_mem _ s, fun a b h T _ hb => by
    obtain rfl := Option.some_injective _ h
    exact hb⟩
  comp_mem {s t u} f g hf hg := ⟨MorphismProperty.comp_mem _ f g hf.1 hg.1, fun a c h T hT hc => by
    obtain ⟨b, hb, hbc⟩ := Option.bind_eq_some_iff.1 h
    exact hf.2 a b hb T hT (hg.2 b c hbc T hT hc)⟩

/-- The families of disjoint boxes all of whose boxes belong to one member of `𝒰`. -/
abbrev BoxesInOne (𝒰 : Set (Set (RnBox n))) : Type :=
  {s : BoxesIn (univ : Set (RnBox n)) // ∃ M ∈ 𝒰, ∀ a, s.tuple.box a ∈ M}

namespace BoxesInOne

variable {k : ℕ} (𝒰 : Set (Set (RnBox n)))

/-- The families of disjoint boxes in one member as families of boxes. -/
def toBoxTuple : BoxesInOne 𝒰 ⥤ BoxTuple n :=
  (Subtype.mono_coe _).functor ⋙ BoxesIn.toBoxTuple univ

/-- The renumberings of families of disjoint boxes in one member that keep flats. -/
abbrev keepsFlats : MorphismProperty (BoxesInOne 𝒰) :=
  (BoxTuple.keepsFlats S 𝒯).inverseImage (toBoxTuple 𝒰)

/-- The index sets of families of disjoint boxes. -/
def shapeFunctor : BoxesInOne 𝒰 ⥤ FinPtd.{0} :=
  toBoxTuple 𝒰 ⋙ BoxTuple.indexFunctor n

variable {S 𝒯 𝒰}

theorem keepsFlats_iff {s t : BoxesInOne 𝒰} (h : s ⟶ t) :
    keepsFlats S 𝒯 𝒰 h ↔ Function.Bijective (BoxesIn.index (leOfHom h)) ∧ ∀ a, ∀ T ∈ 𝒯,
      (t.1.tuple.box (BoxesIn.index (leOfHom h) a)).Meets S T →
      (s.1.tuple.box a).Meets S T :=
  and_congr (BoxesIn.reindexing_iff (L := univ) (s := s.1) (t := t.1) (homOfLE (leOfHom h)))
    ⟨fun h' a => h' a _ rfl, fun h' a b e => by
      obtain rfl := Option.some_injective _ e
      exact h' a⟩

/-- Renumberings have invertible maps of index sets. -/
theorem isIso_shapeFunctor_map ⦃s t : BoxesInOne 𝒰⦄ (f : s ⟶ t) (hf : keepsFlats S 𝒯 𝒰 f) :
    IsIso ((shapeFunctor 𝒰).map f) :=
  BoxTuple.isIso_indexFunctor_map hf.1

/-- The family renumbered along a bijection. -/
def renumbered (s : BoxesInOne 𝒰) {m : ℕ} (ε : Fin s.1.tuple.card ≃ Fin m) : BoxesInOne 𝒰 :=
  ⟨⟨⟨m, fun b => s.1.tuple.box (ε.symm b)⟩, fun _ => mem_univ _,
    fun _ _ hne => s.1.disjoint (ε.symm.injective.ne hne)⟩,
    s.2.imp fun _ hM => ⟨hM.1, fun b => hM.2 (ε.symm b)⟩⟩

/-- Renumbering is an isomorphism. -/
def renumberIso (s : BoxesInOne 𝒰) {m : ℕ} (ε : Fin s.1.tuple.card ≃ Fin m) :
    s ≅ renumbered s ε where
  hom := homOfLE fun a => ⟨ε a, (congrArg s.1.tuple.box (ε.symm_apply_apply a)).ge⟩
  inv := homOfLE fun b => ⟨ε.symm b, le_rfl⟩
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

theorem index_renumberIso_hom (s : BoxesInOne 𝒰) {m : ℕ} (ε : Fin s.1.tuple.card ≃ Fin m)
    (a : Fin s.1.tuple.card) : BoxesIn.index (leOfHom (renumberIso s ε).hom) a = ε a :=
  BoxesIn.index_eq (t := (renumbered s ε).1) _ (congrArg s.1.tuple.box (ε.symm_apply_apply a)).ge

theorem index_renumberIso_inv (s : BoxesInOne 𝒰) {m : ℕ} (ε : Fin s.1.tuple.card ≃ Fin m)
    (b : Fin m) : BoxesIn.index (leOfHom (renumberIso s ε).inv) b = ε.symm b :=
  BoxesIn.index_eq (s := (renumbered s ε).1) _ le_rfl

/-- Isomorphisms of index sets lift to renumberings that keep flats. -/
theorem liftsIsosIn_shapeFunctor :
    ChainLevel.LiftsIsosIn (keepsFlats S 𝒯 𝒰) (shapeFunctor 𝒰) := by
  intro s X e
  obtain ⟨ε, hε⟩ := ChainLevels.exists_equiv_of_isIso e.hom
  refine ⟨_, renumberIso s ε, rfl, (keepsFlats_iff _).2
    ⟨(funext (index_renumberIso_hom s ε)) ▸ ε.bijective, fun a T _ h => ?_⟩, (keepsFlats_iff _).2
    ⟨(funext (index_renumberIso_inv s ε)) ▸ ε.symm.bijective, fun b T _ h => ?_⟩,
    (Category.comp_id _).trans (funext fun a =>
      (congrArg some (index_renumberIso_hom s ε a)).trans (hε a).symm)⟩
  · exact (congrArg (fun b : Fin s.1.tuple.card => (s.1.tuple.box b).Meets S T)
      ((congrArg ε.symm (index_renumberIso_hom s ε a)).trans (ε.symm_apply_apply a))).mp h
  · exact (congrArg (fun a : Fin s.1.tuple.card => (s.1.tuple.box a).Meets S T)
      (index_renumberIso_inv s ε b)).mp h

instance (c d : ChainLevel (keepsFlats S 𝒯 𝒰) k) : Subsingleton (c ⟶ d) :=
  ⟨fun _ _ => WideSubcategory.hom_ext _
    (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

section Flags

variable {x : ComposableArrows FinPtd.{0} k}

variable (x) in
/-- All maps of a chain are total. -/
def IsTotal : Prop :=
  ∀ (r r' : Fin (k + 1)) (h : r ≤ r') (a : Fin (x.obj r).card), ∃ b, chainMap x h a = some b

theorem parent_last (p : ChainIndex x) (h : p.1 = Fin.last k) : (chainForest x).parent p = none :=
  dif_neg (by simp [h])

theorem root_level (hx : IsTotal x) (r : (chainForest x).Root) : r.1.1 = Fin.last k := by
  by_contra h
  have hlt : r.1.1.val < k := Fin.val_lt_last h
  obtain ⟨b, hb⟩ := hx r.1.1 ⟨r.1.1.val + 1, Nat.add_lt_add_right hlt 1⟩ (Nat.le_succ _) r.1.2
  exact Option.some_ne_none _
    ((chainParent_of_map x (q := ⟨_, b⟩) rfl (Nat.le_succ _) hb).symm.trans r.2)

variable (z : ((chainForest x).disjointShape n).Flag)

theorem le_of_chainMap {p q : ChainIndex x} (hle : p.1 ≤ q.1)
    (h : chainMap x hle p.2 = some q.2) : z.1 p ≤ z.1 q := by
  have hz : (chainForest x).Carries z.1 1 := ((chainForest x).carries_one_iff z.1).2
    ⟨z.2.le, fun a a' hs => z.2.disjoint a a' (.inl hs), fun _ => subset_univ _⟩
  have := relMap_onBox_le hz hle h
  rwa [BoxForest.relMap, BoxForest.toRoot_one, BoxForest.toRoot_one, inv_one, one_mul,
    BoxMap.onBox_one] at this

theorem disjoint_of_level (hx : IsTotal x) (r : Fin (k + 1))
    {a a' : Fin (x.obj r).card} (hne : a ≠ a') :
    Disjoint (z.1 ⟨r, a⟩).set (z.1 ⟨r, a'⟩).set := by
  obtain ⟨b, hb⟩ := hx r (Fin.last k) (Fin.le_last r) a
  obtain ⟨b', hb'⟩ := hx r (Fin.last k) (Fin.le_last r) a'
  by_cases h : b = b'
  · subst h
    have hz : (chainForest x).Carries z.1 1 := ((chainForest x).carries_one_iff z.1).2
      ⟨z.2.le, fun a a' hs => z.2.disjoint a a' (.inl hs), fun _ => subset_univ _⟩
    have := relMap_disjoint hz (p := ⟨r, a⟩) (p' := ⟨r, a'⟩) (q := ⟨Fin.last k, b⟩) rfl
      (fun e => hne (eq_of_heq (Sigma.mk.inj e).2)) (Fin.le_last r) (Fin.le_last r) hb hb'
    simpa [BoxForest.relMap, BoxForest.toRoot_one] using this
  · exact (z.2.disjoint ⟨Fin.last k, b⟩ ⟨Fin.last k, b'⟩
      (.inr ⟨parent_last _ rfl, parent_last _ rfl, trivial⟩)
      fun e => h (eq_of_heq (Sigma.mk.inj e).2)).mono
        (RnBox.set_mono (le_of_chainMap z (p := ⟨r, a⟩) (q := ⟨_, b⟩) (Fin.le_last r) hb))
        (RnBox.set_mono (le_of_chainMap z (p := ⟨r, a'⟩) (q := ⟨_, b'⟩) (Fin.le_last r) hb'))

end Flags

section Fibre

variable {x : ComposableArrows FinPtd.{0} k} (hx : IsTotal x) (h𝒰 : ∀ M ∈ 𝒰, IsLowerSet M)

include hx h𝒰 in
theorem mem_of_level (z : (chainForest x).KeptFlag S 𝒯 𝒰) :
    ∃ M ∈ 𝒰, ∀ p, z.flag.1 p ∈ M := by
  obtain ⟨M, hM, hz⟩ := z.mem
  refine ⟨M, hM, fun p => ?_⟩
  obtain ⟨b, hb⟩ := hx p.1 (Fin.last k) (Fin.le_last _) p.2
  exact h𝒰 M hM (le_of_chainMap z.flag (q := ⟨_, b⟩) (Fin.le_last _) hb)
    (hz ⟨⟨_, b⟩, parent_last _ rfl⟩)

/-- One level of a flag. -/
def flagLevel (z : (chainForest x).KeptFlag S 𝒯 𝒰) (r : Fin (k + 1)) : BoxesInOne 𝒰 :=
  ⟨⟨⟨(x.obj r).card, fun a => z.flag.1 ⟨r, a⟩⟩, fun _ => mem_univ _,
    fun _ _ hne => disjoint_of_level z.flag hx r hne⟩,
    (mem_of_level hx h𝒰 z).imp fun _ hM => ⟨hM.1, fun a => hM.2 ⟨r, a⟩⟩⟩

theorem monotone_flagLevel (z : (chainForest x).KeptFlag S 𝒯 𝒰) : Monotone (flagLevel hx h𝒰 z) :=
  fun r r' h a => by
    obtain ⟨b, hb⟩ := hx r r' h a
    exact ⟨b, le_of_chainMap z.flag (p := ⟨r, a⟩) (q := ⟨r', b⟩) h hb⟩

/-- A flag as a chain of families of disjoint boxes. -/
def flagChain (z : (chainForest x).KeptFlag S 𝒯 𝒰) : ChainLevel (keepsFlats S 𝒯 𝒰) k :=
  ⟨(monotone_flagLevel hx h𝒰 z).functor⟩

theorem index_flagLevel {z z' : (chainForest x).KeptFlag S 𝒯 𝒰} (r : Fin (k + 1))
    (h : flagLevel hx h𝒰 z r ≤ flagLevel hx h𝒰 z' r) {a : Fin (x.obj r).card}
    (ha : z.flag.1 ⟨r, a⟩ ≤ z'.flag.1 ⟨r, a⟩) : BoxesIn.index h a = a :=
  BoxesIn.index_eq (s := (flagLevel hx h𝒰 z r).1) (t := (flagLevel hx h𝒰 z' r).1) h ha

theorem flagChain_shape (z : (chainForest x).KeptFlag S 𝒯 𝒰) :
    (ChainLevel.shape (shapeFunctor 𝒰) isIso_shapeFunctor_map k).obj (flagChain hx h𝒰 z) = ⟨x⟩ := by
  refine congrArg Core.mk (CategoryTheory.Functor.hext (fun _ => rfl) fun r r' f => ?_)
  refine heq_of_eq (funext fun a => ?_)
  obtain ⟨b, hb⟩ := hx r r' (leOfHom f) a
  rw [Subsingleton.elim f (homOfLE (leOfHom f))]
  exact (congrArg some (BoxesIn.index_eq (s := (flagLevel hx h𝒰 z r).1)
    (t := (flagLevel hx h𝒰 z r').1) _
      (le_of_chainMap z.flag (p := ⟨r, a⟩) (q := ⟨r', b⟩) (leOfHom f) hb))).trans hb.symm

/-- A map of flags as a map of chains. -/
def flagChainMap {z z' : (chainForest x).KeptFlag S 𝒯 𝒰} (h : z ≤ z') :
    flagChain hx h𝒰 z ⟶ flagChain hx h𝒰 z' :=
  have hr r : flagLevel hx h𝒰 z r ≤ flagLevel hx h𝒰 z' r := fun a => ⟨a, h.1 ⟨r, a⟩⟩
  ⟨{ app := fun r => homOfLE (hr r)
     naturality := fun _ _ _ => Subsingleton.elim _ _ },
    fun r => (keepsFlats_iff _).2 ⟨cast (congrArg Function.Bijective
      (funext fun a => (index_flagLevel hx h𝒰 r (hr r) (h.1 ⟨r, a⟩)).symm)) Function.bijective_id,
      fun a T hT hz => h.2 ⟨r, a⟩ T hT ((congrArg (fun b => (z'.flag.1 ⟨r, b⟩).Meets S T)
        (index_flagLevel hx h𝒰 r (hr r) (h.1 ⟨r, a⟩))).mp hz)⟩⟩

theorem shape_map_flagChainMap {z z' : (chainForest x).KeptFlag S 𝒯 𝒰} (h : z ≤ z') :
    (ChainLevel.shape (shapeFunctor 𝒰) isIso_shapeFunctor_map k).map (flagChainMap hx h𝒰 h) =
      eqToHom ((flagChain_shape hx h𝒰 z).trans (flagChain_shape hx h𝒰 z').symm) := by
  refine Core.hom_ext (NatTrans.ext (funext fun r => ?_))
  rw [ChainLevel.eqToHom_core, eqToHom_app]
  exact funext fun a => congrArg some (index_flagLevel hx h𝒰 r _ (h.1 ⟨r, a⟩))

/-- A map of chains over the shape raises every box and keeps the flats that it meets. -/
theorem le_of_shape_map {z z' : (chainForest x).KeptFlag S 𝒯 𝒰}
    (φ : flagChain hx h𝒰 z ⟶ flagChain hx h𝒰 z')
    (e : (ChainLevel.shape (shapeFunctor 𝒰) isIso_shapeFunctor_map k).map φ =
      eqToHom ((flagChain_shape hx h𝒰 z).trans (flagChain_shape hx h𝒰 z').symm)) : z ≤ z' := by
  have key r a : BoxesIn.index (leOfHom (φ.hom.app r)) a = a := by
    have h : ((ChainLevel.shape (shapeFunctor 𝒰) isIso_shapeFunctor_map k).map φ).iso.hom.app r =
        (eqToHom ((flagChain_shape hx h𝒰 z).trans (flagChain_shape hx h𝒰 z').symm)).iso.hom.app r :=
      by rw [e]
    rw [ChainLevel.eqToHom_core, eqToHom_app] at h
    exact Option.some_injective _ (congrFun h a)
  refine ⟨fun ⟨r, a⟩ => ?_, fun ⟨r, a⟩ T hT hz => ?_⟩
  · have := BoxesIn.le_index (leOfHom (φ.hom.app r)) a
    rw [key r a] at this
    exact this
  · exact ((keepsFlats_iff _).1 (φ.property r)).2 a T hT
      ((congrArg (fun b => (z'.flag.1 ⟨r, b⟩).Meets S T) (key r a)).mpr hz)

theorem map_eq_eqToHom_of_fiber {X G : Type*} [Category* X] [Category* G] {π : X ⥤ G} {g : G}
    {a b : π.Fiber g} (φ : a ⟶ b) : π.map φ.1 = eqToHom (a.2.trans b.2.symm) := by
  have := φ.2
  rw [IsHomLift.fac' π (𝟙 g) φ.1]
  simp

omit hx h𝒰 in
theorem isTotal_of_shape {c : ChainLevel (keepsFlats S 𝒯 𝒰) k}
    (h : (ChainLevel.shape (shapeFunctor 𝒰) isIso_shapeFunctor_map k).obj c = ⟨x⟩) : IsTotal x := by
  obtain rfl : c.obj ⋙ shapeFunctor 𝒰 = x := congrArg Core.of h
  exact fun _ _ _ _ => ⟨_, rfl⟩

omit hx h𝒰 in
/-- The chains over a shape, as flags. -/
def flagOfChain (c : ChainLevel (keepsFlats S 𝒯 𝒰) k) :
    (chainForest (c.obj ⋙ shapeFunctor 𝒰)).KeptFlag S 𝒯 𝒰 := by
  have hx : IsTotal (c.obj ⋙ shapeFunctor 𝒰) := fun _ _ _ _ => ⟨_, rfl⟩
  refine ⟨⟨fun p => (c.obj.obj p.1).1.tuple.box p.2, fun p q h => ?_, fun p p' h hne => ?_,
    fun _ => fun _ _ _ => mem_univ _⟩,
    (c.obj.obj (Fin.last k)).2.imp fun M hM => ⟨hM.1, fun r => ?_⟩⟩
  · obtain ⟨-, hle, hb⟩ := chainParent_eq_some _ h
    rw [← Option.some_injective _ hb]
    exact BoxesIn.le_index _ _
  · obtain ⟨r, a⟩ := p
    obtain ⟨r', a'⟩ := p'
    have he : r = r' := by
      rcases h with ⟨q, hq, hq'⟩ | ⟨hp, hp', -⟩
      · exact Fin.ext (Nat.succ_injective
          ((chainParent_eq_some _ hq).1.symm.trans (chainParent_eq_some _ hq').1))
      · exact (root_level hx ⟨_, hp⟩).trans (root_level hx ⟨_, hp'⟩).symm
    subst he
    exact (c.obj.obj r).1.disjoint fun e => hne (Sigma.ext rfl (heq_of_eq e))
  · obtain ⟨⟨r, a⟩, hr⟩ := r
    obtain rfl : r = Fin.last k := root_level hx ⟨⟨r, a⟩, hr⟩
    exact hM.2 a

theorem exists_flagChain_eq {c : ChainLevel (keepsFlats S 𝒯 𝒰) k}
    (h : (ChainLevel.shape (shapeFunctor 𝒰) isIso_shapeFunctor_map k).obj c = ⟨x⟩) :
    ∃ z, flagChain hx h𝒰 z = c := by
  obtain rfl : c.obj ⋙ shapeFunctor 𝒰 = x := congrArg Core.of h
  refine ⟨flagOfChain c, ?_⟩
  obtain ⟨c⟩ := c
  exact congrArg WideSubcategory.mk
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Subsingleton.elim _ _))

variable (S 𝒯) in
/-- Flags as chains over their shape. -/
def toFibre : (chainForest x).KeptFlag S 𝒯 𝒰 ⥤
    (ChainLevel.shape (shapeFunctor 𝒰) (isIso_shapeFunctor_map (S := S) (𝒯 := 𝒯)) k).Fiber ⟨x⟩ where
  obj z := ⟨flagChain hx h𝒰 z, flagChain_shape hx h𝒰 z⟩
  map {z z'} h := ⟨flagChainMap hx h𝒰 (leOfHom h),
    IsHomLift.of_fac' _ _ _ (flagChain_shape hx h𝒰 z) (flagChain_shape hx h𝒰 z')
      ((shape_map_flagChainMap hx h𝒰 (leOfHom h)).trans (by simp))⟩
  map_id _ := Subtype.ext (Subsingleton.elim _ _)
  map_comp _ _ := Subtype.ext (Subsingleton.elim _ _)

/-- The chains over a shape are exactly the flags. -/
theorem isEquivalence_toFibre : (toFibre S 𝒯 hx h𝒰).IsEquivalence := by
  have : (toFibre S 𝒯 hx h𝒰).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : (toFibre S 𝒯 hx h𝒰).Full := ⟨fun φ =>
    ⟨homOfLE (le_of_shape_map hx h𝒰 φ.1 (map_eq_eqToHom_of_fiber φ)),
      Subtype.ext (Subsingleton.elim _ _)⟩⟩
  have : (toFibre S 𝒯 hx h𝒰).EssSurj := ⟨fun c => by
    obtain ⟨z, hz⟩ := exists_flagChain_eq hx h𝒰 c.2
    exact ⟨z, ⟨eqToIso (Subtype.ext hz)⟩⟩⟩
  exact { }

end Fibre

end BoxesInOne

end FactorizationHomology
