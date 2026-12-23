/-
Cocones at a surface, read on the families of unions of planes over it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Families.Reps
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension

/-!
# Cocones at a surface on families

A family of unions of planes over one surface factors through the one-member family of the union
of its images, so a cocone on the unions of planes over the surface gives one on the families.

* `exists_unionFactor`, `exists_glue_family`: the factorisation, and its continuity.
* `singleRepresentatives M`: the one-member families over the one-member family of `M`.
* `FamPseudo.MemberLift`, `FamPseudo.exists_memberLift`: the cocone on families, with its legs at
  one-member families.
-/

open CategoryTheory Set InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open OperadicNerve Surface

variable {M N : Surface.{w + 1} false}

theorem singleHom_eq_memberwise (e : M ⟶ N) :
    Mfld2Op.singleHom e = memberwise (X := surfSingle N) (A := fun _ => M) (B := fun _ => N)
      fun _ => e :=
  hom_ext_slots (funext fun i => (index_singleHom e i).trans ((congrArg some
    (Subsingleton.elim (α := Fin 1) 0 i)).trans (congrFun (index_memberwise (X := surfSingle N) (A := fun _ => M)
      (B := fun _ => N)
      fun _ => e) i).symm))
    fun i j hF hG => by
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
      rw [slot_singleHom]
      exact (slot_memberwise _ i hG).symm

theorem mono_singleHom (e : M ⟶ N) : Mono (Mfld2Op.singleHom e) := by
  rw [singleHom_eq_memberwise]
  exact mono_memberwise _

theorem index_comp_singleHom {X : SurfFam.{w}} (g : X ⟶ surfSingle M) (e : M ⟶ N) (i : Fin X.1) :
    Fam.Hom.index (g ≫ Mfld2Op.singleHom e) i = Fam.Hom.index g i :=
  (Fam.Hom.index_comp _ _ i).trans (by
    rcases Fam.Hom.index g i with _ | j
    · rfl
    · exact (index_singleHom e j).trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)))

variable {D : DiskFam.{w}} {K : DiskSurf.{w}}

/-- The slots of a morphism to a one-member family at the members it keeps. -/
abbrev keptSlot (c : D.1 ⟶ surfSingle M) (i : {i : Fin D.1.1 // Fam.Hom.index c i = some 0}) :
    D.1.2 i.1 ⟶ M :=
  slot c i.2

theorem eq_of_comp_singleHom {c : D.1 ⟶ surfSingle K.1} (hc : IsCover (keptSlot c))
    {a b : K.1 ⟶ N} (h : c ≫ Mfld2Op.singleHom a = c ≫ Mfld2Op.singleHom b) : a = b := by
  refine hc.hom_ext fun i => ?_
  have key : ∀ g : K.1 ⟶ N, slot (c ≫ Mfld2Op.singleHom g)
      ((index_comp_singleHom c g i.1).trans i.2) = keptSlot c i ≫ g := fun g =>
    (slot_comp c _ i.2 (index_singleHom g 0) _).trans
      (congrArg (slot c i.2 ≫ ·) (slot_singleHom g _))
  exact ((key a).symm.trans (slot_congr h _ _)).trans (key b)

/-- Continuous families over a one-member family glue over a cover. -/
theorem exists_glue_family {c : D.1 ⟶ surfSingle K.1} (hc : IsCover (keptSlot c)) {T : Type*}
    [TopologicalSpace T] {φ : T → (D.1 ⟶ surfSingle N)} (hφ : Continuous φ)
    (h : ∀ t, Fam.Hom.index (φ t) = Fam.Hom.index c) :
    ∃ ψ : C(T, K.1 ⟶ N), ∀ t, c ≫ Mfld2Op.singleHom (ψ t) = φ t := by
  have hi : ∀ (t : T) (i : {i : Fin D.1.1 // Fam.Hom.index c i = some 0}),
      Fam.Hom.index (φ t) i.1 = some (0 : Fin 1) := fun t i => (congrFun (h t) i.1).trans i.2
  choose ψ hψ using fun t => hc.exists_glue (fun i => slot (φ t) (hi t i))
    fun i i' hne => disjoint_slot (φ t) (fun e => hne (Subtype.ext e)) (hi t i) (hi t i')
  refine ⟨⟨ψ, hc.continuous_of_comp ψ fun i => ?_⟩, fun t => ?_⟩
  · exact (continuous_slot hφ fun t => hi t i).congr fun t => (hψ t i).symm
  · refine hom_ext_slots ((funext (index_comp_singleHom c (ψ t))).trans (h t).symm)
      fun i j hF hG => ?_
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hk : Fam.Hom.index c i = some (0 : Fin 1) := (congrFun (h t) i).symm.trans hG
    refine (slot_comp c _ hk (index_singleHom (ψ t) 0) hF).trans ?_
    rw [slot_singleHom]
    exact hψ t ⟨i, hk⟩

/-- A family of unions of planes over one surface factors through a cover of a union of planes. -/
theorem exists_unionFactor (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) :
    ∃ (K : DiskSurf.{w}) (e : K.1 ⟶ M) (c : D.1 ⟶ surfSingle K.1),
      IsCover (keptSlot c) ∧ Fam.Hom.index c = Fam.Hom.index f ∧
        c ≫ Mfld2Op.singleHom e = f := by
  obtain ⟨K, e, t, hK, ht, hte⟩ := exists_union
    (ι := {i : Fin D.1.1 // Fam.Hom.index f i = some 0}) (fun i => D.2 i.1) (fun i => slot f i.2)
    fun i i' hne => disjoint_slot f (fun h => hne (Subtype.ext h)) i.2 i'.2
  have hone : ∀ (i : Fin D.1.1) (j : Fin 1), Fam.Hom.index f i = some j →
      Fam.Hom.index f i = some (0 : Fin 1) :=
    fun i j h => h.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))
  obtain ⟨c, hc, hcs⟩ := exists_hom_of_slots (X := D.1) (Y := surfSingle K)
    (Fam.Hom.index (X := D.1) (Y := surfSingle M) f) (fun i j h => t ⟨i, hone i j h⟩)
    (fun i j h => Surface.Hom.injective _) fun i i' hne j h h' =>
      ht.disjoint (show (⟨i, hone i j h⟩ : {i // Fam.Hom.index f i = some (0 : Fin 1)}) ≠
        ⟨i', hone i' j h'⟩ from fun e => hne (congrArg Subtype.val e))
  refine ⟨⟨K, hK⟩, e, c, ⟨fun i i' hne => ?_, fun y => ?_⟩, hc, ?_⟩
  · have h₀ := (congrFun hc i.1).symm.trans i.2
    have h₀' := (congrFun hc i'.1).symm.trans i'.2
    change Disjoint (range (Hom.toContinuousMap (slot c i.2)))
      (range (Hom.toContinuousMap (slot c i'.2)))
    rw [hcs i.1 0 h₀ i.2, hcs i'.1 0 h₀' i'.2]
    exact ht.disjoint fun e => hne (Subtype.ext (congrArg (fun a => a.1) e))
  · obtain ⟨i, x, hx⟩ := ht.exists_eq y
    refine ⟨⟨i.1, (congrFun hc i.1).trans i.2⟩, x, ?_⟩
    change Hom.toContinuousMap (slot c _) x = y
    rw [hcs i.1 0 i.2]
    exact hx
  · refine hom_ext_slots ((funext (index_comp_singleHom c e)).trans hc) fun i j hF hG => ?_
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (slot_comp c _ ((congrFun hc i).trans hG) (index_singleHom e 0) hF).trans ?_
    rw [slot_singleHom, hcs i 0 hG]
    exact hte ⟨i, hG⟩

/-- The union of the images of a family over one surface. -/
def unionFactor (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) : Σ K : DiskSurf.{w}, (K.1 ⟶ M) :=
  ⟨(exists_unionFactor D f).choose, (exists_unionFactor D f).choose_spec.choose⟩

/-- The morphism to the union of the images. -/
def toUnion (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) :
    D.1 ⟶ surfSingle (unionFactor D f).1.1 :=
  (exists_unionFactor D f).choose_spec.choose_spec.choose

theorem isCover_toUnion (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) :
    IsCover (keptSlot (toUnion D f)) :=
  (exists_unionFactor D f).choose_spec.choose_spec.choose_spec.1

theorem index_toUnion (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) :
    Fam.Hom.index (toUnion D f) = Fam.Hom.index f :=
  (exists_unionFactor D f).choose_spec.choose_spec.choose_spec.2.1

theorem toUnion_comp (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) :
    toUnion D f ≫ Mfld2Op.singleHom (unionFactor D f).2 = f :=
  (exists_unionFactor D f).choose_spec.choose_spec.choose_spec.2.2

theorem exists_toUnion_glue (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) {T : Type*}
    [TopologicalSpace T] {φ : T → (D.1 ⟶ surfSingle N)} (hφ : Continuous φ)
    (h : ∀ t, Fam.Hom.index (φ t) = Fam.Hom.index f) :
    ∃ ψ : C(T, (unionFactor D f).1.1 ⟶ N), ∀ t, toUnion D f ≫ Mfld2Op.singleHom (ψ t) = φ t :=
  exists_glue_family (isCover_toUnion D f) hφ fun t => (h t).trans (index_toUnion D f).symm

theorem exists_unionHom {D D' : DiskFam.{w}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ surfSingle M)
    (f : D.1 ⟶ surfSingle M) (w : a ≫ f' = f) :
    ∃ q : (unionFactor D f).1.1 ⟶ (unionFactor D' f').1.1,
      toUnion D f ≫ Mfld2Op.singleHom q = a ≫ toUnion D' f' ∧
        q ≫ (unionFactor D' f').2 = (unionFactor D f).2 := by
  have hidx : Fam.Hom.index (a ≫ toUnion D' f') = Fam.Hom.index f := funext fun i => by
    rw [Fam.Hom.index_comp, index_toUnion, ← Fam.Hom.index_comp, w]
  obtain ⟨ψ, hψ⟩ := exists_toUnion_glue D f
    (φ := fun _ : PUnit.{1} => a ≫ toUnion D' f') continuous_const fun _ => hidx
  refine ⟨ψ PUnit.unit, hψ _, eq_of_comp_singleHom (isCover_toUnion D f) ?_⟩
  rw [singleHom_comp, ← Category.assoc, hψ, Category.assoc, toUnion_comp, w, toUnion_comp]

/-- The one-member families over a one-member family. -/
def singleRepresentatives (M : Surface.{w + 1} false) :
    DiskFunctor.Representatives (FamPseudo.HasMembers (Surface.IsDiskUnion false)) (surfSingle M)
      (Σ K : DiskSurf.{w}, (K.1 ⟶ M)) where
  obj p := diskSingle p.1
  incl p := Mfld2Op.singleHom p.2
  mono p := mono_singleHom p.2
  rep D f := unionFactor D f
  toRep D f := toUnion D f
  toRep_incl D f := toUnion_comp D f
  exists_repHom a f' f w := by
    obtain ⟨q, hq, hqe⟩ := exists_unionHom a f' f w
    exact ⟨Mfld2Op.singleHom q, hq, singleHom_comp_eq hqe⟩

theorem exists_eq_singleHom {K K' : DiskSurf.{w}} {e : K.1 ⟶ M} {e' : K'.1 ⟶ M}
    (a : (diskSingle K).1 ⟶ (diskSingle K').1)
    (w : a ≫ Mfld2Op.singleHom e' = Mfld2Op.singleHom e) :
    ∃ q : K.1 ⟶ K'.1, a = Mfld2Op.singleHom q ∧ q ≫ e' = e := by
  have h : Fam.Hom.index a (0 : Fin 1) = some (0 : Fin 1) :=
    (index_comp_singleHom a e' 0).symm.trans
      ((congrArg (Fam.Hom.index · (0 : Fin 1)) w).trans (index_singleHom e 0))
  refine ⟨slot a h, hom_ext_slots (funext fun i => ?_) fun i j hF hG => ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h.trans (index_singleHom _ 0).symm
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (slot_singleHom _ hG).symm
  · have hh := (index_comp_singleHom a e' 0).trans h
    exact (congrArg (slot a h ≫ ·) (slot_singleHom e' (index_singleHom e' 0)).symm).trans
      ((slot_comp a _ h (index_singleHom e' 0) hh).symm.trans
        ((slot_congr w hh (index_singleHom e 0)).trans (slot_singleHom e _)))

namespace FamPseudo

variable {k : Type w} [CommRing k] (V : DiskPseudo.{w} k)

theorem eval_map_singleHom {K K' : DiskSurf.{w}} (a : (diskSingle K).1 ⟶ (diskSingle K').1)
    (q : K.1 ⟶ K'.1) (ha : a = Mfld2Op.singleHom q) (x : (V.obj (diskSingle K)).total) :
    ((V.surfaceMap K K').obj ⟨q⟩).obj ((V.eval K).obj x) =
      (V.eval K').obj (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨a⟩).obj x) := by
  subst ha
  exact congrArg (fun y => (V.eval K').obj
    (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom q⟩).obj y))
      (V.eval_diag_obj K x)

theorem comp_eqToHom_conj {A : Type*} [Category A] {a b c d e e' : A} {p : a = b} {u : b ⟶ c}
    {v : a ⟶ d} {q : d = c} {r : d = e} {r' : e = e'} {r'' : e' = c}
    (h : eqToHom p ≫ u = v ≫ eqToHom q) :
    eqToHom p ≫ u = (v ≫ eqToHom r) ≫ eqToHom r' ≫ eqToHom r'' := by
  rw [h]
  simp

theorem eval_mapComp {K K' K'' : DiskSurf.{w}} {a : (diskSingle K).1 ⟶ (diskSingle K').1}
    {b : (diskSingle K').1 ⟶ (diskSingle K'').1} {c : (diskSingle K).1 ⟶ (diskSingle K'').1}
    {qa : K.1 ⟶ K'.1} {qb : K'.1 ⟶ K''.1} {qc : K.1 ⟶ K''.1}
    (ha : a = Mfld2Op.singleHom qa) (hb : b = Mfld2Op.singleHom qb)
    (hc : c = Mfld2Op.singleHom qc) (habc : a ≫ b = c) (hq : qa ≫ qb = qc)
    (x : (V.obj (diskSingle K)).total) :
    eqToHom (V.eval_map_singleHom c qc hc x) ≫ (V.eval K'').map
        ((V.diskFunctor.mapComp (D := diskSingle K) (D' := diskSingle K') (D'' := diskSingle K'')
          a b c habc).hom.app x) =
      (V.surfaceComp qa qb qc hq).hom.app ((V.eval K).obj x) ≫
        ((V.surfaceMap K' K'').obj ⟨qb⟩).map (eqToHom (V.eval_map_singleHom a qa ha x)) ≫
          eqToHom (V.eval_map_singleHom b qb hb _) := by
  subst ha hb hc
  have h := eq_natural_map (V.diskFunctor.mapComp (D := diskSingle K) (D' := diskSingle K')
    (D'' := diskSingle K'') (Mfld2Op.singleHom qa) (Mfld2Op.singleHom qb)
    (Mfld2Op.singleHom qc) habc).hom (V.eval K'') (V.eval_diag_obj K x)
  rw [V.surfaceComp_app qa qb qc hq, eqToHom_map]
  exact (comp_eqToHom_conj h).trans rfl

variable {V} {E : Type (w + 1)} [Category.{w} E] {M : Surface.{w + 1} false}
  (G : V.surfaceFunctor.PathCocone M E)

theorem eqToHom_flip {A : Type*} [Category A] {a a' b b' : A} {p : a = a'} {f : a' ⟶ b'} {g : a ⟶ b}
    {q : b = b'} (h : eqToHom p ≫ f = g ≫ eqToHom q) :
    f ≫ eqToHom q.symm = eqToHom p.symm ≫ g := by
  subst p q
  simpa using h

theorem map_eval_square (V : DiskPseudo.{w} k) {K K' : DiskSurf.{w}} (q : K.1 ⟶ K'.1)
    {x x' : (V.obj (diskSingle K)).total} (u : x ⟶ x') :
    ((V.surfaceMap K K').obj ⟨q⟩).map ((V.eval K).map u) ≫
        eqToHom (V.eval_map_singleHom (Mfld2Op.singleHom q) q rfl x') =
      eqToHom (V.eval_map_singleHom (Mfld2Op.singleHom q) q rfl x) ≫ (V.eval K').map
        (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom q⟩).map u) :=
  eqToHom_flip (V.map_diag_eval ((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj
    ⟨Mfld2Op.singleHom q⟩ ⋙ V.eval K') u)

theorem square_comp {A : Type*} [Category A] {a b c a' b' c' : A} {p : a ⟶ a'} {l : a ⟶ b}
    {l' : a' ⟶ b'} {q : b ⟶ b'} {m : b ⟶ c} {m' : b' ⟶ c'} {r : c ⟶ c'}
    (h₁ : p ≫ l' = l ≫ q) (h₂ : q ≫ m' = m ≫ r) : p ≫ l' ≫ m' = (l ≫ m) ≫ r := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- The comparison of the legs of a cocone at a morphism of one-member families over the
surface. -/
def singleCell {p p' : Σ K : DiskSurf.{w}, (K.1 ⟶ M)}
    (a : (diskSingle p.1).1 ⟶ (diskSingle p'.1).1) (q : p.1.1 ⟶ p'.1.1)
    (ha : a = Mfld2Op.singleHom q) (hq : q ≫ p'.2 = p.2) :
    V.eval p.1 ⋙ G.cocone.leg p.1 p.2 ≅
      (V.diskFunctor.map (diskSingle p.1) (diskSingle p'.1)).obj ⟨a⟩ ⋙ V.eval p'.1 ⋙
        G.cocone.leg p'.1 p'.2 :=
  NatIso.ofComponents
    (fun x => (G.cocone.cell q p'.2 p.2 hq).app ((V.eval p.1).obj x) ≪≫
      (G.cocone.leg p'.1 p'.2).mapIso (eqToIso (V.eval_map_singleHom a q ha x)))
    fun {x x'} u => by
      subst ha
      have h₁ := (G.cocone.cell q p'.2 p.2 hq).hom.naturality ((V.eval p.1).map u)
      have h₂ := map_square (G.cocone.leg p'.1 p'.2) (map_eval_square V q u)
      exact square_comp h₁ h₂

theorem cell_paste {A B : Type*} [Category A] [Category B] (L : A ⥤ B) {o o₁ o₂ : B}
    {s₀ s₁ t u v : A}
    {ca : o ⟶ o₁} {le : o₁ ⟶ o₂} {cb : o₂ ⟶ L.obj s₁} {cb₀ : o₁ ⟶ L.obj s₀} {m : s₀ ⟶ s₁}
    {e₁ : s₁ ⟶ t} {cc : o ⟶ L.obj u} {sc : u ⟶ s₀} {e₂ : u ⟶ v} {ev : v ⟶ t}
    (h₁ : le ≫ cb = cb₀ ≫ L.map m) (h₂ : ca ≫ cb₀ = cc ≫ L.map sc)
    (h₃ : e₂ ≫ ev = sc ≫ m ≫ e₁) :
    (ca ≫ le) ≫ cb ≫ L.map e₁ = (cc ≫ L.map e₂) ≫ L.map ev := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, ← L.map_comp, ← L.map_comp, Category.assoc,
    ← L.map_comp, h₃]

/-- The cocone on the one-member families of a cocone at a surface. -/
def singleCocone : (singleRepresentatives M).Cocone V.diskFunctor E where
  app p := V.eval p.1 ⋙ G.cocone.leg p.1 p.2
  iso a w := singleCell G a (exists_eq_singleHom a w).choose
    (exists_eq_singleHom a w).choose_spec.1 (exists_eq_singleHom a w).choose_spec.2
  iso_comp {i j l} a b c hc ha hb hc' x := by
    obtain ⟨qa, hqa, hqa'⟩ := exists_eq_singleHom a ha
    obtain ⟨qb, hqb, hqb'⟩ := exists_eq_singleHom b hb
    obtain ⟨qc, hqc, hqc'⟩ := exists_eq_singleHom c hc'
    have hu : ∀ {p p' : Σ K : DiskSurf.{w}, (K.1 ⟶ M)}
        (u : (diskSingle p.1).1 ⟶ (diskSingle p'.1).1)
        {q q' : p.1.1 ⟶ p'.1.1} (h : u = Mfld2Op.singleHom q) (h' : u = Mfld2Op.singleHom q')
        (hq : q ≫ p'.2 = p.2) (hq' : q' ≫ p'.2 = p.2),
        singleCell G u q h hq = singleCell G u q' h' hq' := fun {p p'} u {q q'} h h' hq hq' => by
      have := mono_hom p'.2
      obtain rfl : q = q' := (cancel_mono p'.2).1 (hq.trans hq'.symm)
      rfl
    rw [hu a _ hqa _ hqa', hu b _ hqb _ hqb', hu c _ hqc _ hqc']
    have := mono_hom l.2
    have hq : qa ≫ qb = qc := (cancel_mono l.2).1 (by rw [Category.assoc, hqb', hqa', hqc'])
    exact cell_paste (G.cocone.leg l.1 l.2)
      ((G.cocone.cell qb l.2 j.2 hqb').hom.naturality (eqToHom (V.eval_map_singleHom a qa hqa x)))
      (G.cocone.cell_comp qa qb qc l.2 j.2 i.2 hq hqb' hqa' hqc' ((V.eval i.1).obj x))
      (V.eval_mapComp hqa hqb hqc hc hq x)

/-- A cocone on families over a one-member family, with its legs at one-member families. -/
structure MemberLift where
  /-- The cocone on families. -/
  cocone : V.diskFunctor.PathCocone (surfSingle M) E
  /-- Its restriction to one-member families. -/
  iso : ((singleRepresentatives M).restriction V.diskFunctor E).obj cocone.cocone ≅ singleCocone G

variable (S : V.diskFunctor.SliceCocone (surfSingle M) E)
  (i₀ : ((singleRepresentatives M).restriction V.diskFunctor E).obj S ≅ singleCocone G)

/-- The leg at a one-member family. -/
def legIso (K : DiskSurf.{w}) (e : K.1 ⟶ M) :
    S.leg (diskSingle K) (Mfld2Op.singleHom e) ≅ V.eval K ⋙ G.cocone.leg K e where
  hom := i₀.hom.app ⟨K, e⟩
  inv := i₀.inv.app ⟨K, e⟩
  hom_inv_id := (DiskFunctor.Representatives.Cocone.comp_app i₀.hom i₀.inv ⟨K, e⟩).symm.trans
    (congrArg (fun m : DiskFunctor.Representatives.Cocone.Hom _ _ => m.app ⟨K, e⟩) i₀.hom_inv_id)
  inv_hom_id := (DiskFunctor.Representatives.Cocone.comp_app i₀.inv i₀.hom ⟨K, e⟩).symm.trans
    (congrArg (fun m : DiskFunctor.Representatives.Cocone.Hom _ _ => m.app ⟨K, e⟩) i₀.inv_hom_id)

theorem legIso_natural {K K' : DiskSurf.{w}} {a : (diskSingle K).1 ⟶ (diskSingle K').1}
    {q : K.1 ⟶ K'.1} (ha : a = Mfld2Op.singleHom q) {e : K.1 ⟶ M} {e' : K'.1 ⟶ M}
    (hq : q ≫ e' = e) (w : a ≫ Mfld2Op.singleHom e' = Mfld2Op.singleHom e)
    (x : (V.obj (diskSingle K)).total) :
    (S.cell a (Mfld2Op.singleHom e') (Mfld2Op.singleHom e) w).hom.app x ≫
        (legIso G S i₀ K' e').hom.app _ =
      (legIso G S i₀ K e).hom.app x ≫ (G.cocone.cell q e' e hq).hom.app ((V.eval K).obj x) ≫
        (G.cocone.leg K' e').map (eqToHom (V.eval_map_singleHom a q ha x)) := by
  have h := NatTrans.congr_app (i₀.hom.comm (i := ⟨K, e⟩) (j := ⟨K', e'⟩) a w) x
  have := mono_hom e'
  have hq' : (exists_eq_singleHom (e := e) (e' := e') a w).choose = q := (cancel_mono e').1
    ((exists_eq_singleHom (e := e) (e' := e') a w).choose_spec.2.trans hq.symm)
  refine Eq.trans h.symm (congrArg (_ ≫ ·) ?_)
  subst hq'
  rfl

/-- The action of a path of maps of a union of planes, at its one-member family. -/
def singleMove (K : DiskSurf.{w}) {e e' : K.1 ⟶ M} (ε : Path e e') :
    S.leg (diskSingle K) (Mfld2Op.singleHom e) ⟶ S.leg (diskSingle K) (Mfld2Op.singleHom e') :=
  (legIso G S i₀ K e).hom ≫ Functor.whiskerLeft (V.eval K) (G.action.move K ε) ≫
    (legIso G S i₀ K e').inv

theorem move_natural {A : Type*} [Category A] {a₀ a₀' a b₀ b₀' b c c₀ d d₀ : A} {sc : a₀ ⟶ a}
    {I' : a ⟶ c} {I : a₀ ⟶ a₀'} {gc : a₀' ⟶ c₀} {le : c₀ ⟶ c} {mv : c ⟶ d} {mv₀ : c₀ ⟶ d₀}
    (J' : b ≅ d) (J : b₀ ≅ b₀') (sc' : b₀ ≅ b) (gc' : b₀' ≅ d₀) (le' : d₀ ≅ d)
    (h₁ : sc ≫ I' = I ≫ gc ≫ le) (h₂ : sc'.hom ≫ J'.hom = J.hom ≫ gc'.hom ≫ le'.hom)
    (h₃ : le ≫ mv = mv₀ ≫ le'.hom) :
    sc ≫ (I' ≫ mv ≫ J'.inv) ≫ sc'.inv = I ≫ (gc ≫ mv₀ ≫ gc'.inv) ≫ J.inv := by
  rw [← cancel_mono (sc'.hom ≫ J'.hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h₁, h₃, h₂]
  simp

theorem singleMove_natural {K K' : DiskSurf.{w}} (q : K.1 ⟶ K'.1) {e e' : K'.1 ⟶ M}
    (ε : Path e e') {d d' : K.1 ⟶ M} (h : q ≫ e = d) (h' : q ≫ e' = d') :
    S.push (X := diskSingle K) (D := diskSingle K') (Mfld2Op.singleHom q) (singleMove G S i₀ K' ε)
        (singleHom_comp_eq h) (singleHom_comp_eq h') =
      singleMove G S i₀ K (pathPrecomp (Surface.continuous_comp.{w + 1} false) q ε h h') := by
  ext x
  refine Eq.trans ?_ (congrArg (fun φ : G.cocone.leg K d ⟶ G.cocone.leg K d' =>
    (legIso G S i₀ K d).hom.app x ≫ φ.app ((V.eval K).obj x) ≫ (legIso G S i₀ K d').inv.app x)
      (G.action.move_precomp q ε h h').symm)
  exact move_natural ((legIso G S i₀ K' e').app _) ((legIso G S i₀ K d').app x)
    ((S.cell _ _ _ (singleHom_comp_eq h')).app x) ((G.cocone.cell q e' d' h').app _)
    ((G.cocone.leg K' e').mapIso (eqToIso (V.eval_map_singleHom _ q rfl x)))
    (legIso_natural G S i₀ rfl h (singleHom_comp_eq h) x)
    (legIso_natural G S i₀ rfl h' (singleHom_comp_eq h') x)
    ((G.action.move K' ε).naturality (eqToHom (V.eval_map_singleHom _ q rfl x)))

theorem act_natural {A : Type*} [Category A] {a₀ a₀' a b₀ b₀' b c c₀ d d₀ : A} {sc : a₀ ⟶ a}
    {I' : a ⟶ c} {I : a₀ ⟶ a₀'} {gc : a₀' ⟶ c₀} {le : c₀ ⟶ c} {sm : a ⟶ b} {gm : c ⟶ d}
    {gm₀ : c₀ ⟶ d₀}
    (J' : b ≅ d) (J : b₀ ≅ b₀') (sc' : b₀ ≅ b) (gc' : b₀' ≅ d₀) (le' : d₀ ≅ d)
    (h₁ : sc ≫ I' = I ≫ gc ≫ le) (h₂ : sc'.hom ≫ J'.hom = J.hom ≫ gc'.hom ≫ le'.hom)
    (h₃ : sm ≫ J'.hom = I' ≫ gm) (h₄ : le ≫ gm = gm₀ ≫ le'.hom) :
    sc ≫ sm ≫ sc'.inv = I ≫ (gc ≫ gm₀ ≫ gc'.inv) ≫ J.inv := by
  rw [← cancel_mono (sc'.hom ≫ J'.hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h₃, reassoc_of% h₁, h₄, h₂]
  simp

theorem act_singleHom {K K' : DiskSurf.{w}} {q q' : K.1 ⟶ K'.1} (α : Path q q') (e : K'.1 ⟶ M)
    {d d' : K.1 ⟶ M} (h : q ≫ e = d) (h' : q' ≫ e = d') :
    S.act (X := diskSingle K) (D := diskSingle K') (α.map continuous_singleHom)
        (Mfld2Op.singleHom e) (singleHom_comp_eq h) (singleHom_comp_eq h') =
      singleMove G S i₀ K (pathPostcomp (Surface.continuous_comp.{w + 1} false) α e h h') := by
  ext x
  refine Eq.trans ?_ (congrArg (fun φ : G.cocone.leg K d ⟶ G.cocone.leg K d' =>
    (legIso G S i₀ K d).hom.app x ≫ φ.app ((V.eval K).obj x) ≫ (legIso G S i₀ K d').inv.app x)
      (G.action.move_postcomp α e h h').symm)
  exact act_natural ((legIso G S i₀ K' e).app _) ((legIso G S i₀ K d').app x)
    ((S.cell _ _ _ (singleHom_comp_eq h')).app x) ((G.cocone.cell q' e d' h').app _)
    ((G.cocone.leg K' e).mapIso (eqToIso (V.eval_map_singleHom _ q' rfl x)))
    (legIso_natural G S i₀ rfl h (singleHom_comp_eq h) x)
    (legIso_natural G S i₀ rfl h' (singleHom_comp_eq h') x)
    ((legIso G S i₀ K' e).hom.naturality (((V.diskFunctor.map (diskSingle K) (diskSingle K')).map
      (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk (α.map continuous_singleHom))).app x))
    (map_square (G.cocone.leg K' e) (eq_natural_map ((V.diskFunctor.map (diskSingle K)
      (diskSingle K')).map (X := ⟨_⟩) (Y := ⟨_⟩)
        (Path.Homotopic.Quotient.mk (α.map continuous_singleHom))) (V.eval K')
          (V.eval_diag_obj K x)))

theorem whisker_conj_comp {A B T : Type*} [Category A] [Category B] [Category T] (W : A ⥤ B)
    {P₀ P₁ P₂ : B ⥤ T} {L₀ L₁ L₂ : A ⥤ T} (e₀ : L₀ ≅ W ⋙ P₀) (e₁ : L₁ ≅ W ⋙ P₁)
    (e₂ : L₂ ≅ W ⋙ P₂) (φ : P₀ ⟶ P₁) (ψ : P₁ ⟶ P₂) :
    e₀.hom ≫ Functor.whiskerLeft W (φ ≫ ψ) ≫ e₂.inv =
      (e₀.hom ≫ Functor.whiskerLeft W φ ≫ e₁.inv) ≫
        e₁.hom ≫ Functor.whiskerLeft W ψ ≫ e₂.inv := by
  simp [Functor.whiskerLeft_comp]

/-- A path of maps of a family to the surface is one at the union of the images. -/
theorem exists_unionPath {D : DiskFam.{w}} {f g : D.1 ⟶ surfSingle M} (γ : Path f g) :
    ∃ (e' : (unionFactor D f).1.1 ⟶ M) (ε : Path (unionFactor D f).2 e'),
      ∀ t, toUnion D f ≫ Mfld2Op.singleHom (ε t) = γ t := by
  have hconst : ∀ t, Fam.Hom.index (γ t) = Fam.Hom.index f := fun t =>
    ((((Fam.isLocallyConstant_hom_index D.1 (surfSingle M)).comp_continuous
      γ.continuous).apply_eq_of_isPreconnected isPreconnected_univ (x := t) (y := 0)
        (mem_univ _) (mem_univ _))).trans (congrArg Fam.Hom.index γ.source)
  obtain ⟨ψ, hψ⟩ := exists_toUnion_glue D f γ.continuous hconst
  have h0 : ψ 0 = (unionFactor D f).2 := eq_of_comp_singleHom (isCover_toUnion D f)
    (((hψ 0).trans γ.source).trans (toUnion_comp D f).symm)
  exact ⟨ψ 1, { toFun := ψ, continuous_toFun := ψ.continuous, source' := h0, target' := rfl }, hψ⟩

/-- The action of a path of maps of a family, through the union of the images. -/
def move (D : DiskFam.{w}) {f g : D.1 ⟶ surfSingle M} (γ : Path f g) : S.leg D f ⟶ S.leg D g :=
  S.push (toUnion D f) (singleMove G S i₀ (unionFactor D f).1
      (exists_unionPath γ).choose_spec.choose)
    (toUnion_comp D f)
    (by
      have h := (exists_unionPath γ).choose_spec.choose_spec 1
      rwa [Path.target, Path.target] at h)

/-- The action may be computed through any factorisation of the path. -/
theorem move_eq (D : DiskFam.{w}) {f g : D.1 ⟶ surfSingle M} (γ : Path f g) {K : DiskSurf.{w}}
    (c : D.1 ⟶ surfSingle K.1) {e e' : K.1 ⟶ M} (ε : Path e e')
    (h : ∀ t, c ≫ Mfld2Op.singleHom (ε t) = γ t) (h₀ : c ≫ Mfld2Op.singleHom e = f)
    (h₁ : c ≫ Mfld2Op.singleHom e' = g) :
    move G S i₀ D γ = S.push (X := D) (D := diskSingle K) c (singleMove G S i₀ K ε) h₀ h₁ := by
  have hfun : Fam.Hom.index c = Fam.Hom.index f :=
    (funext (index_comp_singleHom c e)).symm.trans (congrArg Fam.Hom.index h₀)
  obtain ⟨ψ, hψ⟩ := exists_toUnion_glue D f (φ := fun _ : PUnit.{1} => c) continuous_const
    fun _ => hfun
  generalize hε' : (exists_unionPath γ).choose_spec.choose = ε'
  have hε : ∀ t, toUnion D f ≫ Mfld2Op.singleHom (ε' t) = γ t :=
    hε' ▸ (exists_unionPath γ).choose_spec.choose_spec
  have key : ∀ t, ψ PUnit.unit ≫ ε t = ε' t := fun t => by
    refine eq_of_comp_singleHom (isCover_toUnion D f) ?_
    rw [singleHom_comp, ← Category.assoc, hψ, h t, hε t]
  have k₀ : ψ PUnit.unit ≫ e = (unionFactor D f).2 := by simpa using key 0
  have k₁ : ψ PUnit.unit ≫ e' = (exists_unionPath γ).choose := by simpa using key 1
  obtain rfl : ε' = pathPrecomp (Surface.continuous_comp.{w + 1} false) (ψ PUnit.unit) ε k₀
      k₁ := Path.ext (funext fun t => (key t).symm)
  rw [move, hε', ← singleMove_natural G S i₀ (ψ PUnit.unit) ε k₀ k₁]
  exact S.push_push (Y := D) (X := diskSingle (unionFactor D f).1) (D := diskSingle K) _ _ c
    (hψ _) _ _ _ _ _ _ _

/-- The action of the path classes of maps of families. -/
def memberAction : S.PathAction where
  move := move G S i₀
  move_congr D {f g γ γ'} hh := by
    obtain ⟨H⟩ := hh
    have hconst : ∀ z, Fam.Hom.index (H z) = Fam.Hom.index f := fun z =>
      ((((Fam.isLocallyConstant_hom_index D.1 (surfSingle M)).comp_continuous
        H.continuous).apply_eq_of_isPreconnected isPreconnected_univ (x := z) (y := (0, 0))
          (mem_univ _) (mem_univ _))).trans (congrArg Fam.Hom.index
            ((H.apply_zero 0).trans γ.source))
    obtain ⟨ψ, hψ⟩ := exists_toUnion_glue D f H.continuous hconst
    obtain ⟨e', ε, hε⟩ := exists_unionPath γ
    obtain ⟨e'', ε', hε'⟩ := exists_unionPath γ'
    have hc := isCover_toUnion D f
    obtain rfl : e' = e'' := eq_of_comp_singleHom hc (by
      rw [← ε.target, ← ε'.target, hε, hε', γ.target, γ'.target])
    have heq : ∀ z t, H z = t → ∀ a, toUnion D f ≫ Mfld2Op.singleHom a = t → ψ z = a :=
      fun z t hz a ha => eq_of_comp_singleHom hc (((hψ z).trans hz).trans ha.symm)
    have hom : Path.Homotopic ε ε' := ⟨
      { toFun := ψ
        continuous_toFun := ψ.continuous
        map_zero_left := fun t => heq _ _ (H.apply_zero t) _ (hε t)
        map_one_left := fun t => heq _ _ (H.apply_one t) _ (hε' t)
        prop' := fun s t ht => heq _ _ (H.eq_fst s ht) _ (hε t) }⟩
    rw [move_eq G S i₀ D γ (toUnion D f) ε hε (toUnion_comp D f) (by simpa using hε 1),
      move_eq G S i₀ D γ' (toUnion D f) ε' hε' (toUnion_comp D f) (by simpa using hε' 1)]
    congr 1
    unfold singleMove
    rw [G.action.move_congr _ hom]
  move_refl D f := by
    rw [move_eq G S i₀ D (Path.refl f) (toUnion D f) (Path.refl (unionFactor D f).2)
      (fun t => toUnion_comp D f) (toUnion_comp D f) (toUnion_comp D f), singleMove,
      G.action.move_refl]
    refine (congrArg (fun φ => S.push (X := D) (D := diskSingle _) (toUnion D f) φ
      (toUnion_comp D f)
      (toUnion_comp D f)) ?_).trans (S.push_id _ _ _)
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)
  move_trans D {f g h} γ γ' := by
    obtain ⟨e', ε, hε⟩ := exists_unionPath γ
    have hg : toUnion D f ≫ Mfld2Op.singleHom e' = g := by simpa using hε 1
    have hconst : ∀ t, Fam.Hom.index (γ' t) = Fam.Hom.index f := fun t =>
      ((((Fam.isLocallyConstant_hom_index D.1 (surfSingle M)).comp_continuous
        γ'.continuous).apply_eq_of_isPreconnected isPreconnected_univ (x := t) (y := 0)
          (mem_univ _) (mem_univ _))).trans
            ((congrArg Fam.Hom.index (γ'.source.trans hg.symm)).trans
            ((funext (index_comp_singleHom (toUnion D f) e')).trans (index_toUnion D f)))
    obtain ⟨ψ, hψ⟩ := exists_toUnion_glue D f γ'.continuous hconst
    have hs : ψ 0 = e' := eq_of_comp_singleHom (isCover_toUnion D f)
      (((hψ 0).trans γ'.source).trans hg.symm)
    let ε₂ : Path e' (ψ 1) :=
      { toFun := ψ, continuous_toFun := ψ.continuous, source' := hs, target' := rfl }
    have hh : toUnion D f ≫ Mfld2Op.singleHom (ψ 1) = h := (hψ 1).trans γ'.target
    rw [move_eq G S i₀ D γ (toUnion D f) ε hε (toUnion_comp D f) hg,
      move_eq G S i₀ D γ' (toUnion D f) ε₂ hψ hg hh,
      move_eq G S i₀ D (γ.trans γ') (toUnion D f) (ε.trans ε₂) (fun t => by
        simp only [Path.trans_apply]
        split_ifs
        · exact hε _
        · exact hψ _) (toUnion_comp D f) hh,
      ← S.push_comp]
    congr 1
    exact (congrArg (fun φ => (legIso G S i₀ _ _).hom ≫ Functor.whiskerLeft (V.eval _) φ ≫
      (legIso G S i₀ _ _).inv) (G.action.move_trans _ ε ε₂)).trans
        (whisker_conj_comp _ (legIso G S i₀ _ _) (legIso G S i₀ _ _) (legIso G S i₀ _ _) _ _)
  move_postcomp {X D a a'} α f {h h'} w w' := by
    have hidx : ∀ t, Fam.Hom.index (α t) = Fam.Hom.index a := fun t =>
      ((((Fam.isLocallyConstant_hom_index X.1 D.1).comp_continuous
        α.continuous).apply_eq_of_isPreconnected isPreconnected_univ (x := t) (y := 0)
          (mem_univ _) (mem_univ _))).trans (congrArg Fam.Hom.index α.source)
    have hcont : Continuous fun t => α t ≫ toUnion D f :=
      (OperadicNerve.Fam.continuous_comp_hom _ _ _).comp (α.continuous.prodMk continuous_const)
    obtain ⟨ψ, hψ⟩ := exists_toUnion_glue X h hcont fun t => by
      rw [← w]
      funext i
      simp only [Fam.Hom.index_comp, hidx t, index_toUnion]
    let jp : Path (ψ 0) (ψ 1) :=
      { toFun := ψ, continuous_toFun := ψ.continuous, source' := rfl, target' := rfl }
    have hc₀ : toUnion X h ≫ Mfld2Op.singleHom (ψ 0) = a ≫ toUnion D f := by simpa using hψ 0
    have hc₁ : toUnion X h ≫ Mfld2Op.singleHom (ψ 1) = a' ≫ toUnion D f := by simpa using hψ 1
    have hstep : ∀ t, toUnion X h ≫ Mfld2Op.singleHom (ψ t ≫ (unionFactor D f).2) = α t ≫ f :=
      fun t => by rw [singleHom_comp, ← Category.assoc, hψ, Category.assoc, toUnion_comp]
    rw [move_eq G S i₀ X
        (pathPostcomp (fun P Q R => OperadicNerve.Fam.continuous_comp_hom P Q R) α f w w')
        (toUnion X h)
        (pathPostcomp (Surface.continuous_comp.{w + 1} false) jp (unionFactor D f).2 rfl rfl) hstep
        (by simpa [w] using hstep 0) (by simpa [w'] using hstep 1),
      ← act_singleHom G S i₀ jp (unionFactor D f).2 rfl rfl]
    refine (S.push_act (X := X) (D := diskSingle (unionFactor X h).1)
      (D' := diskSingle (unionFactor D f).1) (toUnion X h) (jp.map continuous_singleHom) _ _ _ hc₀
      hc₁ _ _ (by rw [Category.assoc, toUnion_comp, w])
      (by rw [Category.assoc, toUnion_comp, w'])).trans ?_
    exact (S.act_eq_of_eq _ (pathPostcomp
      (fun P Q R => OperadicNerve.Fam.continuous_comp_hom P Q R) α (toUnion D f) rfl rfl)
        (fun t => hψ t) _ _ _ _ _).trans
      (S.act_postcomp (X := X) (D := D) (D' := diskSingle (unionFactor D f).1) α (toUnion D f) _ f
        (toUnion_comp D f) rfl rfl w w' (by rw [Category.assoc, toUnion_comp, w])
        (by rw [Category.assoc, toUnion_comp, w']))
  move_precomp {X D} a {f f'} γ {h h'} w w' := by
    obtain ⟨e', ε, hε⟩ := exists_unionPath γ
    have hf' : toUnion D f ≫ Mfld2Op.singleHom e' = f' := by simpa using hε 1
    rw [move_eq G S i₀ X _ (a ≫ toUnion D f) ε (fun t => by rw [Category.assoc, hε]; rfl)
        (by rw [Category.assoc, toUnion_comp, w]) (by rw [Category.assoc, hf', w']),
      move_eq G S i₀ D γ (toUnion D f) ε hε (toUnion_comp D f) hf']
    exact (S.push_push (Y := X) (X := D) (D := diskSingle (unionFactor D f).1) a (toUnion D f) _ rfl
      _ _ _ _ _ _ _).symm

/-- Every cocone at a surface has one on families. -/
theorem exists_memberLift : Nonempty (MemberLift G) := by
  let S := ((singleRepresentatives M).restriction V.diskFunctor E).objPreimage (singleCocone G)
  let i₀ := ((singleRepresentatives M).restriction V.diskFunctor E).objObjPreimageIso
    (singleCocone G)
  exact ⟨⟨⟨S, memberAction G S i₀⟩, i₀⟩⟩

end FamPseudo

end FactorizationHomology.Bridge

end
