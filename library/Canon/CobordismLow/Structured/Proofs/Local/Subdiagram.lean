import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Subdiagram
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Subdiagrams and attaching maps

The subdiagrams of a diagram of spaces, their unions and inclusions. A subdiagram `W` that is
covered by a smaller one `V` and the image of a map `φ`, injective outside the preimage of `V`,
is the pushout of `V` along that preimage, so the inclusion of `V` in `W` is local when that of
the preimage is.

## Main definitions

* `CobordismLow.Local.Sub F`: the subdiagrams of `F`.
* `CobordismLow.Local.sigmaDiagram`: disjoint unions of diagrams.

## Main results

* `CobordismLow.Local.Sub.isLocal_of_attach`: locality of attaching along a local map.
* `CobordismLow.Local.Sub.isLocal_of_chain`: locality of countable unions.
* `CobordismLow.Local.isLocal_sigmaMap`: locality of disjoint unions.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

variable {N : ℕ}

/-- A subdiagram of a diagram of spaces. -/
structure Sub (F : (Diagram N)) where
  /-- The simplices of the subdiagram. -/
  set : ∀ d, (F.obj d).Subcomplex
  map_mem : ∀ {d d' : (Index N)} (a : d ⟶ d') {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
    z ∈ (set d).obj l → (F.map a).app l z ∈ (set d').obj l

namespace Sub

variable {F P : (Diagram N)}

/-- Membership of a simplex in a subdiagram. -/
def Mem (s : Sub F) {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l) : Prop :=
  z ∈ (s.set d).obj l

/-- The subdiagram of the simplices with a property that faces, degeneracies and the maps of the
diagram keep. -/
def ofMem (p : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ}, (F.obj d).obj l → Prop)
    (hl : ∀ {d : (Index N)} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (z : (F.obj d).obj l),
      p z → p ((F.obj d).map f z))
    (hd : ∀ {d d' : (Index N)} (a : d ⟶ d') {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      p z → p ((F.map a).app l z)) : Sub F where
  set _ :=
    { obj := fun _ ↦ {z | p z}
      map := fun f z hz ↦ hl f z hz }
  map_mem := fun {_ _} a {_} z hz ↦ hd a z hz

/-- Membership is kept by faces and degeneracies. -/
theorem mem_map (s : Sub F) {d : (Index N)} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    {z : (F.obj d).obj l} (h : s.Mem z) : s.Mem ((F.obj d).map f z) :=
  (s.set d).map f h

/-- Membership is kept by the maps of the diagram. -/
theorem mem_app (s : Sub F) {d d' : (Index N)} (a : d ⟶ d') {l : SimplexCategoryᵒᵖ}
    {z : (F.obj d).obj l} (h : s.Mem z) : s.Mem ((F.map a).app l z) :=
  s.map_mem a z h

/-- Subdiagrams with the same simplices are equal. -/
@[ext]
theorem ext {s t : Sub F}
    (h : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), s.Mem z ↔ t.Mem z) :
    s = t := by
  obtain ⟨S, hS⟩ := s
  obtain ⟨T, hT⟩ := t
  obtain rfl : S = T := funext fun d ↦ Subfunctor.ext (funext fun l ↦ Set.ext fun z ↦ h z)
  rfl

instance : LE (Sub F) where
  le s t := ∀ ⦃d : (Index N)⦄ ⦃l : SimplexCategoryᵒᵖ⦄ (z : (F.obj d).obj l), s.Mem z → t.Mem z

instance : PartialOrder (Sub F) where
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ z hz := h' z (h z hz)
  le_antisymm _ _ h h' := Sub.ext fun z ↦ ⟨fun hz ↦ h z hz, fun hz ↦ h' z hz⟩

/-- The union of a family of subdiagrams. -/
def iUnion {ι : Sort*} (s : ι → Sub F) : Sub F :=
  ofMem (fun z ↦ ∃ i, (s i).Mem z) (fun f _ ⟨i, h⟩ ↦ ⟨i, (s i).mem_map f h⟩)
    fun a _ _ ⟨i, h⟩ ↦ ⟨i, (s i).mem_app a h⟩

/-- The union of two subdiagrams. -/
def union (s t : Sub F) : Sub F :=
  ofMem (fun z ↦ s.Mem z ∨ t.Mem z) (fun f _ h ↦ h.imp (s.mem_map f) (t.mem_map f))
    fun a _ _ h ↦ h.imp (s.mem_app a) (t.mem_app a)

/-- The whole diagram. -/
def full (F : (Diagram N)) : Sub F :=
  ofMem (fun _ ↦ True) (fun _ _ h ↦ h) fun _ _ _ h ↦ h

/-- The subdiagram without simplices. -/
def empty (F : (Diagram N)) : Sub F :=
  ofMem (fun _ ↦ False) (fun _ _ h ↦ h) fun _ _ _ h ↦ h

/-- The simplices that a map sends into a subdiagram. -/
def preimage (φ : P ⟶ F) (s : Sub F) : Sub P :=
  ofMem (fun {d l} z ↦ s.Mem ((φ.app d).app l z))
    (fun {d _ _} f z h ↦ by
      rw [NatTrans.naturality_apply]
      exact s.mem_map f h)
    fun {d d'} a l z h ↦ by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) l) z
      exact (show (φ.app d').app l ((P.map a).app l z) = (F.map a).app l ((φ.app d).app l z)
        from e).symm ▸ s.mem_app a h

/-- The image of a map. -/
def range (φ : P ⟶ F) : Sub F :=
  ofMem (fun {d l} z ↦ ∃ y, (φ.app d).app l y = z)
    (fun {d _ _} f _ ⟨y, hy⟩ ↦
      ⟨(P.obj d).map f y, by rw [NatTrans.naturality_apply, hy]⟩)
    fun {d d'} a l _ ⟨y, hy⟩ ↦ ⟨(P.map a).app l y, hy ▸
      ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) l) y⟩

/-- A subdiagram as a diagram. -/
abbrev toDiagram (s : Sub F) : (Diagram N) :=
  Canon.subdiagram F s.set s.map_mem

/-- The inclusion of a subdiagram. -/
abbrev ι (s : Sub F) : s.toDiagram ⟶ F :=
  Canon.subdiagramι F s.set s.map_mem

instance (s : Sub F) : Mono s.ι := Canon.mono_subdiagramι F s.set s.map_mem

/-- A map with values in a subdiagram, as a map into it. -/
def lift (φ : P ⟶ F) (s : Sub F)
    (h : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
      s.Mem ((φ.app d).app l z)) : P ⟶ s.toDiagram where
  app d :=
    { app := fun l ↦ ↾fun z ↦ ⟨(φ.app d).app l z, h z⟩
      naturality := fun _ _ f ↦ by
        ext z
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply (φ.app d) f z }
  naturality d d' a := by
    ext l z
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) l) z

/-- A map into a subdiagram followed by its inclusion. -/
theorem lift_ι (φ : P ⟶ F) (s : Sub F)
    (h : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
      s.Mem ((φ.app d).app l z)) : lift φ s h ≫ s.ι = φ :=
  rfl

/-- The inclusion of a smaller subdiagram in a larger one. -/
def homOfLE {s t : Sub F} (h : s ≤ t) : s.toDiagram ⟶ t.toDiagram :=
  lift s.ι t fun z ↦ h z.1 z.2

/-- The inclusion of subdiagrams commutes with the inclusions in the diagram. -/
theorem homOfLE_ι {s t : Sub F} (h : s ≤ t) : homOfLE h ≫ t.ι = s.ι :=
  rfl

/-- Inclusions of subdiagrams compose. -/
theorem homOfLE_comp {r s t : Sub F} (h : r ≤ s) (h' : s ≤ t) :
    homOfLE h ≫ homOfLE h' = homOfLE (h.trans h') :=
  rfl

instance {s t : Sub F} (h : s ≤ t) : Mono (homOfLE h) :=
  mono_of_mono_fac (homOfLE_ι h)

/-- The inclusion of the whole diagram is an isomorphism. -/
theorem isIso_ι_full (F : (Diagram N)) : IsIso (full F).ι :=
  ⟨lift (𝟙 F) (full F) fun _ ↦ trivial, (cancel_mono (full F).ι).1 rfl, lift_ι _ _ _⟩

/-- An injective map onto a subdiagram is an isomorphism with it. -/
theorem isIso_lift (φ : P ⟶ F) (s : Sub F)
    (h : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l), s.Mem ((φ.app d).app l z))
    (hinj : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ}, Function.Injective ((φ.app d).app l))
    (hsurj : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), s.Mem z →
      ∃ y, (φ.app d).app l y = z) : IsIso (lift φ s h) :=
  have : ∀ d, IsIso ((lift φ s h).app d) := fun d ↦
    have : ∀ l, IsIso (((lift φ s h).app d).app l) := fun _ ↦ (isIso_iff_bijective _).2
      ⟨fun _ _ e ↦ hinj (congrArg Subtype.val e :), fun z ↦
        let ⟨y, hy⟩ := hsurj z.1 z.2; ⟨y, Subtype.ext hy⟩⟩
    NatIso.isIso_of_isIso_app _
  NatIso.isIso_of_isIso_app _

/-- A map between diagrams without simplices is an isomorphism. -/
theorem isIso_of_isEmpty {A B : (Diagram N)} (f : A ⟶ B)
    (hA : ∀ d l, IsEmpty ((A.obj d).obj l)) (hB : ∀ d l, IsEmpty ((B.obj d).obj l)) : IsIso f :=
  have : ∀ d, IsIso (f.app d) := fun d ↦
    have : ∀ l, IsIso ((f.app d).app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun x ↦ (hA d l).elim x, fun z ↦ (hB d l).elim z⟩
    NatIso.isIso_of_isIso_app _
  NatIso.isIso_of_isIso_app _

/-- A square of diagrams which is a pushout at each index and dimension is a pushout. -/
theorem isPushout_of_app {A B C D : (Diagram N)} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (w : t ≫ r = l ≫ b)
    (h : ∀ d n, IsPushout ((t.app d).app n) ((l.app d).app n) ((r.app d).app n)
      ((b.app d).app n)) : IsPushout t l r b :=
  ⟨⟨w⟩, ⟨evaluationJointlyReflectsColimits _ fun d ↦
    (isColimitMapCoconePushoutCoconeEquiv _ _).symm
      (evaluationJointlyReflectsColimits _ fun n ↦
        (isColimitMapCoconePushoutCoconeEquiv _ _).symm (h d n).isColimit)⟩⟩

/-- A subdiagram covered by a smaller one and the image of a map which is injective outside the
preimage of the smaller one is the pushout along that preimage. -/
theorem isPushout_attach (φ : P ⟶ F) {V W : Sub F} (hVW : V ≤ W)
    (hφ : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l), W.Mem
        ((φ.app d).app l z))
    (hcover : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), W.Mem z →
      V.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    (hinj : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (y y' : (P.obj d).obj l),
      ¬ V.Mem ((φ.app d).app l y) → ¬ V.Mem ((φ.app d).app l y') →
        (φ.app d).app l y = (φ.app d).app l y' → y = y') :
    IsPushout (lift ((preimage φ V).ι ≫ φ) V fun z ↦ z.2) (preimage φ V).ι (homOfLE hVW)
      (lift φ W hφ) := by
  refine isPushout_of_app rfl fun d l ↦ ?_
  have : Mono (((homOfLE hVW).app d).app l) := (mono_iff_injective _).2 fun x y e ↦
    Subtype.ext (congrArg Subtype.val e :)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' hy hy' e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ Subtype.ext e.2,
      fun v y e ↦ ⟨⟨y, ?_⟩, Subtype.ext (congrArg Subtype.val e :).symm, rfl⟩⟩
    change V.Mem ((φ.app d).app l y)
    rw [← show v.1 = (φ.app d).app l y from congrArg Subtype.val e]
    exact v.2
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases hcover z.1 z.2 with h | ⟨y, hy⟩
    · exact Or.inl ⟨⟨z.1, h⟩, rfl⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩
  · exact hinj y y' (fun h ↦ hy ⟨⟨y, h⟩, rfl⟩) (fun h ↦ hy' ⟨⟨y', h⟩, rfl⟩)
      (congrArg Subtype.val e)

/-- Attaching along a local map is local. -/
theorem isLocal_of_attach (φ : P ⟶ F) {V W : Sub F} (hVW : V ≤ W)
    (hφ : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l), W.Mem
        ((φ.app d).app l z))
    (hcover : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), W.Mem z →
      V.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    (hinj : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} (y y' : (P.obj d).obj l),
      ¬ V.Mem ((φ.app d).app l y) → ¬ V.Mem ((φ.app d).app l y') →
        (φ.app d).app l y = (φ.app d).app l y' → y = y')
    (h : IsLocal (preimage φ V).ι) : IsLocal (homOfLE hVW) :=
  h.of_isPushout (isPushout_attach φ hVW hφ hcover hinj)

/-- The inclusion in a subdiagram is local exactly when the inclusion in the diagram is, if the
larger subdiagram is the whole. -/
theorem isLocal_ι_of_le {s t : Sub F} (h : s ≤ t) (hst : IsLocal (homOfLE h))
    (ht : IsLocal t.ι) : IsLocal s.ι :=
  homOfLE_ι h ▸ hst.comp ht

/-- The inclusion of the first of a chain of subdiagrams in their union is local when all the
steps are. -/
theorem isLocal_of_chain (s : ℕ → Sub F) (hle : ∀ n, s n ≤ s (n + 1))
    (h : ∀ n, IsLocal (homOfLE (hle n))) :
    IsLocal (homOfLE (show s 0 ≤ iUnion s from fun _ _ _ hz ↦ ⟨0, hz⟩)) := by
  refine isLocal_of_llp fun A B p hp ↦ ⟨fun {u v} sq ↦ ?_⟩
  let j (n : ℕ) : (s n).toDiagram ⟶ (iUnion s).toDiagram :=
    homOfLE fun _ _ _ hz ↦ ⟨n, hz⟩
  have hstep : ∀ n, ∀ w : (s n).toDiagram ⟶ A, w ≫ p = j n ≫ v →
      ∃ w' : (s (n + 1)).toDiagram ⟶ A, homOfLE (hle n) ≫ w' = w ∧ w' ≫ p = j (n + 1) ≫ v := by
    intro n w hw
    have : HasLiftingProperty (homOfLE (hle n)) p := (h n).llp p hp
    have sq' : CommSq w (homOfLE (hle n)) p (j (n + 1) ≫ v) := ⟨hw.trans rfl⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose next hnext₁ hnext₂ using hstep
  let w : ∀ n, {w : (s n).toDiagram ⟶ A // w ≫ p = j n ≫ v} :=
    fun n ↦ Nat.rec ⟨u, sq.w⟩ (fun n w ↦ ⟨next n w.1 w.2, hnext₂ n w.1 w.2⟩) n
  have hmono : ∀ {m n}, m ≤ n → s m ≤ s n := fun h ↦ monotone_nat_of_le_succ hle h
  have hcompat : ∀ m n (hmn : m ≤ n), homOfLE (hmono hmn) ≫ (w n).1 = (w m).1 := by
    intro m n hmn
    induction hmn with
    | refl => rfl
    | @step n hmn ih =>
      rw [← homOfLE_comp (hmono hmn) (hle n), Category.assoc]
      exact (congrArg (homOfLE (hmono hmn) ≫ ·) (hnext₁ n (w n).1 (w n).2)).trans ih
  have hagree : ∀ {d : (Index N)} {l : SimplexCategoryᵒᵖ} {z : (F.obj d).obj l} (m n : ℕ)
      (hm : (s m).Mem z) (hn : (s n).Mem z),
      ((w m).1.app d).app l ⟨z, hm⟩ = ((w n).1.app d).app l ⟨z, hn⟩ := by
    intro d l z m n hm hn
    rcases le_total m n with h | h
    · rw [← hcompat m n h]
      rfl
    · rw [← hcompat n m h]
      rfl
  let L : (iUnion s).toDiagram ⟶ A :=
    { app := fun d ↦
        { app := fun l ↦ ↾fun z ↦ ((w z.2.choose).1.app d).app l ⟨z.1, z.2.choose_spec⟩
          naturality := fun l l' f ↦ by
            ext z
            refine (hagree _ z.2.choose _ ((s z.2.choose).mem_map f z.2.choose_spec)).trans ?_
            exact NatTrans.naturality_apply ((w z.2.choose).1.app d) f ⟨z.1, z.2.choose_spec⟩ }
      naturality := fun d d' a ↦ by
        ext l z
        refine (hagree _ z.2.choose _ ((s z.2.choose).mem_app a z.2.choose_spec)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ((w z.2.choose).1.naturality a) l)
          ⟨z.1, z.2.choose_spec⟩ }
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · ext d l z
    exact hagree _ 0 _ z.2
  · ext d l z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (w z.2.choose).2 d) l) ⟨z.1, z.2.choose_spec⟩

end Sub

/-- The disjoint union of a family of diagrams. -/
def sigmaDiagram {ι : Type} (X : ι → (Diagram N)) : (Diagram N) where
  obj d :=
    { obj := fun l ↦ Σ i, ((X i).obj d).obj l
      map := fun f ↦ ↾fun z ↦ ⟨z.1, ((X z.1).obj d).map f z.2⟩
      map_id := fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦
        congrArg (Sigma.mk i) (((X i).obj d).map_id_apply l z)
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦
        congrArg (Sigma.mk i) (((X i).obj d).map_comp_apply f g z) }
  map a :=
    { app := fun l ↦ ↾fun z ↦ ⟨z.1, ((X z.1).map a).app l z.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦
        congrArg (Sigma.mk i) (NatTrans.naturality_apply ((X i).map a) f z) }
  map_id d := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦
    congrArg (Sigma.mk i) (ConcreteCategory.congr_hom (NatTrans.congr_app ((X i).map_id d) l) z))
  map_comp a b := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦
    congrArg (Sigma.mk i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((X i).map_comp a b) l) z))

variable {ι : Type} {X Y : ι → (Diagram N)} {A : (Diagram N)}

/-- A summand of a disjoint union. -/
def sigmaι (i : ι) : X i ⟶ sigmaDiagram X where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦ ⟨i, z⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- A map out of a disjoint union. -/
def sigmaDesc (f : ∀ i, X i ⟶ A) : sigmaDiagram X ⟶ A where
  app d :=
    { app := fun l ↦ ↾fun z ↦ ((f z.1).app d).app l z.2
      naturality := fun _ _ g ↦ by
        ext z
        exact NatTrans.naturality_apply ((f z.1).app d) g z.2 }
  naturality d d' a := by
    ext l z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((f z.1).naturality a) l) z.2

/-- The disjoint union of a family of maps. -/
def sigmaMap (f : ∀ i, X i ⟶ Y i) : sigmaDiagram X ⟶ sigmaDiagram Y :=
  sigmaDesc fun i ↦ f i ≫ sigmaι i

/-- Maps out of a disjoint union are determined on the summands. -/
theorem sigma_hom_ext {f g : sigmaDiagram X ⟶ A} (h : ∀ i, sigmaι i ≫ f = sigmaι i ≫ g) :
    f = g := by
  ext d l ⟨i, z⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h i) d) l) z

/-- A disjoint union of local monomorphisms is local. -/
theorem isLocal_sigmaMap (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] (h : ∀ i, IsLocal (f i)) :
    IsLocal (sigmaMap f) := by
  refine isLocal_of_llp fun A B p hp ↦ ⟨fun {u v} sq ↦ ?_⟩
  have : ∀ i, HasLiftingProperty (f i) p := fun i ↦ (h i).llp p hp
  have sq' : ∀ i, CommSq (sigmaι i ≫ u) (f i) p (sigmaι i ≫ v) := fun i ↦
    ⟨by rw [Category.assoc, sq.w]; rfl⟩
  refine CommSq.HasLift.mk' ⟨sigmaDesc fun i ↦ (sq' i).lift, sigma_hom_ext fun i ↦ ?_,
    sigma_hom_ext fun i ↦ ?_⟩
  · exact (sq' i).fac_left
  · exact (sq' i).fac_right

end CobordismLow.Local
