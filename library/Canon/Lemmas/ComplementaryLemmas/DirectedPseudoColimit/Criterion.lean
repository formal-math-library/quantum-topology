import Canon.Lemmas.ComplementaryLemmas.DirectedPseudoColimit
import Canon.Lemmas.Links2.PseudoColimit.Bicolimit

/-!
# When a cocone of a directed system of categories is a colimit

A cocone of a directed system of categories, with coherent transition functors, is a bicolimit if
and only if each object comes from a member of the system, each morphism between images of objects
of a member comes from a later member, and morphisms of a member with the same image become equal in
a later member.

## Main results

* `ComplementaryLemmas.DirectedPseudoColimit.isBicolimit_iff_isEquivalence`: a cocone that factors through
  a bicolimit is one if and only if the factorization is an equivalence.
* `ComplementaryLemmas.DirectedPseudoColimit.isBicolimit_iff`: the criterion.
-/

noncomputable section

universe w

open CategoryTheory Bicategory Published2 Pseudofunctor.Grothendieck
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.DirectedPseudoColimit

section Comparison

variable {J : Type*} [Bicategory J] {F : J ⥤ᵖ Cat.{w, w}} {D E : Cat.{w, w}}
  (σ : F ⟶ Bicolimit.constant J D) (f : D ⟶ E)

/-- The comparison functor of a composite cocone. -/
def compIso (E' : Cat.{w, w}) :
    precomp E' f ⋙ Bicolimit.constantMap J D E' ⋙ precomp (Bicolimit.constant J E') σ ≅
      Bicolimit.constantMap J E E' ⋙ precomp (Bicolimit.constant J E')
        (σ ≫ (Bicolimit.constantMap J D E).obj f) :=
  NatIso.ofComponents (fun v => Pseudofunctor.StrongTrans.isoMk (fun _ => (α_ _ _ _).symm)
    (by
      intro i j u
      ext x
      have h {X Y : E} (b : X ⟶ Y) (v : E ⥤ E') : 𝟙 _ ≫ 𝟙 _ ≫ v.map (𝟙 _ ≫ b ≫ 𝟙 _ ≫
          (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ =
            (𝟙 _ ≫ v.map b ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ := by simp
      exact h (f.toFunctor.map ((σ.naturality u).hom.toNatTrans.app x)) v.toFunctor)) (by
      intro v v' η
      ext i x
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Composition with a functor is an equivalence on all functor categories if and only if the
functor is an equivalence. -/
theorem isEquivalence_precomp_iff :
    (∀ E' : Cat.{w, w}, (precomp E' f).IsEquivalence) ↔ f.toFunctor.IsEquivalence := by
  refine ⟨fun h => ?_, fun h E' => ?_⟩
  · have := h D
    have := h E
    obtain ⟨v, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := precomp D f) (𝟙 D)
    let e' : v ≫ f ≅ 𝟙 E := (precomp E f).preimageIso
      ((α_ f v f).symm ≪≫ whiskerRightIso e f ≪≫ λ_ f ≪≫ (ρ_ f).symm)
    exact (CategoryTheory.Equivalence.mk f.toFunctor v.toFunctor (Cat.Hom.toNatIso e).symm
      (Cat.Hom.toNatIso e')).isEquivalence_functor
  · let g : E ⟶ D := f.toFunctor.inv.toCatHom
    let e : f ≫ g ≅ 𝟙 D := Cat.Hom.isoMk f.toFunctor.asEquivalence.unitIso.symm
    let e' : g ≫ f ≅ 𝟙 E := Cat.Hom.isoMk f.toFunctor.asEquivalence.counitIso
    exact (CategoryTheory.Equivalence.mk (precomp E' f) (precomp E' g)
      ((leftUnitorNatIso _ _).symm ≪≫ (precomposing _ _ E').mapIso e'.symm ≪≫
        associatorNatIsoRight _ _ E')
      ((associatorNatIsoRight _ _ E').symm ≪≫ (precomposing _ _ E').mapIso e ≪≫
        leftUnitorNatIso _ E')).isEquivalence_functor

/-- A cocone that factors through a bicolimit is a bicolimit if and only if the factorization is an
equivalence. -/
theorem isBicolimit_iff_isEquivalence (hσ : Bicolimit.IsBicolimit σ)
    {τ : F ⟶ Bicolimit.constant J E} (e : σ ≫ (Bicolimit.constantMap J D E).obj f ≅ τ) :
    Bicolimit.IsBicolimit τ ↔ f.toFunctor.IsEquivalence := by
  rw [← isEquivalence_precomp_iff]
  refine forall_congr' fun E' => ?_
  have := hσ E'
  let i : precomp E' f ⋙ Bicolimit.constantMap J D E' ⋙ precomp (Bicolimit.constant J E') σ ≅
      Bicolimit.constantMap J E E' ⋙ precomp (Bicolimit.constant J E') τ :=
    compIso σ f E' ≪≫ Functor.isoWhiskerLeft _ ((precomposing _ _ _).mapIso e)
  refine ⟨fun h => ?_, fun h => Functor.isEquivalence_of_iso i⟩
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right _
    (Bicolimit.constantMap J D E' ⋙ precomp (Bicolimit.constant J E') σ)

end Comparison

section Functor

variable {I : Type w} [Preorder I] [IsDirected I (· ≤ ·)] {F : LocallyDiscrete I ⥤ᵖ Cat.{w, w}}

/-- Two objects of the colimit come from one member of the system. -/
theorem exists_iso_level₂ (X Y : PseudoColimit F) :
    ∃ (i : I) (x y : F.obj ⟨i⟩), Nonempty ((level F i).obj x ≅ X) ∧
      Nonempty ((level F i).obj y ≅ Y) := by
  obtain ⟨i, x, ⟨a⟩⟩ := exists_iso_level F X
  obtain ⟨j, y, ⟨b⟩⟩ := exists_iso_level F Y
  obtain ⟨k, hi, hj⟩ := directed_of (· ≤ ·) i j
  exact ⟨k, (push F hi).obj x, (push F hj).obj y, ⟨(pushIso F hi).app x ≪≫ a⟩,
    ⟨(pushIso F hj).app y ≪≫ b⟩⟩

/-- Two parallel morphisms of the colimit come from one member of the system. -/
theorem exists_map_level₂ {X Y : PseudoColimit F} (φ φ' : X ⟶ Y) :
    ∃ (i : I) (x y : F.obj ⟨i⟩) (a : (level F i).obj x ≅ X) (b : (level F i).obj y ≅ Y)
      (g g' : x ⟶ y), a.hom ≫ φ = (level F i).map g ≫ b.hom ∧
        a.hom ≫ φ' = (level F i).map g' ≫ b.hom := by
  obtain ⟨i, x, y, ⟨a⟩, ⟨b⟩⟩ := exists_iso_level₂ X Y
  obtain ⟨j, h, _, g, hg⟩ := exists_map_level F (a.hom ≫ φ ≫ b.inv)
  obtain ⟨k, h', _, g', hg'⟩ := exists_map_level F
    ((pushIso F h).hom.app x ≫ a.hom ≫ φ' ≫ b.inv ≫ (pushIso F h).inv.app y)
  have k₁ {X₁ X₂ X₃ X Y₁ Y₂ Y₃ Y : PseudoColimit F} {r : X₃ ≅ X₂} {p : X₂ ≅ X₁} {a : X₁ ≅ X}
      {r' : Y₃ ≅ Y₂} {q : Y₂ ≅ Y₁} {b : Y₁ ≅ Y} {φ : X ⟶ Y} {g : X₂ ⟶ Y₂} {m : X₃ ⟶ Y₃}
      (hg : a.hom ≫ φ ≫ b.inv = p.inv ≫ g ≫ q.hom) (hm : m ≫ r'.hom = r.hom ≫ g) :
      (r ≪≫ p ≪≫ a).hom ≫ φ = m ≫ (r' ≪≫ q ≪≫ b).hom := by
    have : a.hom ≫ φ = p.inv ≫ g ≫ q.hom ≫ b.hom := by
      rw [← cancel_mono b.inv]
      simpa using hg
    simp [this, reassoc_of% hm]
  have k₂ {X₁ X₂ X₃ X Y₁ Y₂ Y₃ Y : PseudoColimit F} {r : X₃ ≅ X₂} {p : X₂ ≅ X₁} {a : X₁ ≅ X}
      {r' : Y₃ ≅ Y₂} {q : Y₂ ≅ Y₁} {b : Y₁ ≅ Y} {φ : X ⟶ Y} {m : X₃ ⟶ Y₃}
      (hm : p.hom ≫ a.hom ≫ φ ≫ b.inv ≫ q.inv = r.inv ≫ m ≫ r'.hom) :
      (r ≪≫ p ≪≫ a).hom ≫ φ = m ≫ (r' ≪≫ q ≪≫ b).hom := by
    have : r.hom ≫ p.hom ≫ a.hom ≫ φ ≫ b.inv ≫ q.inv = m ≫ r'.hom := by
      rw [hm, r.hom_inv_id_assoc]
    simp [← reassoc_of% this]
  exact ⟨k, _, _, (pushIso F h').app _ ≪≫ (pushIso F h).app x ≪≫ a,
    (pushIso F h').app _ ≪≫ (pushIso F h).app y ≪≫ b, (push F h').map g, g',
    k₁ (p := (pushIso F h).app x) (q := (pushIso F h).app y) hg ((pushIso F h').hom.naturality g),
    k₂ (r := (pushIso F h').app _) (r' := (pushIso F h').app _) hg'⟩

variable {E : Type*} [Category E] (T : PseudoColimit F ⥤ E)

/-- A functor from the colimit is faithful if and only if morphisms of a member with the same value
become equal in a later member. -/
theorem faithful_iff : T.Faithful ↔ ∀ (i : I) (x y : F.obj ⟨i⟩) (g g' : x ⟶ y),
    T.map ((level F i).map g) = T.map ((level F i).map g') →
      ∃ (j : I) (h : i ≤ j), (push F h).map g = (push F h).map g' := by
  refine ⟨fun _ i x y g g' h => (map_level_eq_iff F g g').1 (T.map_injective h), fun h => ⟨?_⟩⟩
  intro X Y φ φ' e
  obtain ⟨i, x, y, a, b, g, g', hg, hg'⟩ := exists_map_level₂ φ φ'
  refine (cancel_epi a.hom).1 (hg.trans (Eq.trans ?_ hg'.symm))
  rw [(map_level_eq_iff F g g').2 (h i x y g g' ?_)]
  rw [← cancel_mono (T.map b.hom), ← T.map_comp, ← T.map_comp]
  exact (congrArg T.map hg).symm.trans ((T.map_comp _ _).trans ((congrArg (T.map a.hom ≫ ·) e).trans
    ((T.map_comp _ _).symm.trans (congrArg T.map hg'))))

/-- A functor from the colimit is full if and only if each morphism between values of objects of a
member comes from a later member. -/
theorem full_iff : T.Full ↔ ∀ (i : I) (x y : F.obj ⟨i⟩)
    (ψ : T.obj ((level F i).obj x) ⟶ T.obj ((level F i).obj y)), ∃ (j : I) (h : i ≤ j)
      (g : (push F h).obj x ⟶ (push F h).obj y), T.map ((pushIso F h).hom.app x) ≫ ψ =
        T.map ((level F j).map g) ≫ T.map ((pushIso F h).hom.app y) := by
  refine ⟨fun _ i x y ψ => ?_, fun h => ⟨fun {X Y} ψ => ?_⟩⟩
  · obtain ⟨φ, rfl⟩ := T.map_surjective ψ
    obtain ⟨j, h, -, g, rfl⟩ := exists_map_level F φ
    refine ⟨j, h, g, ?_⟩
    rw [← T.map_comp, ← T.map_comp]
    simp
  · obtain ⟨i, x, y, ⟨a⟩, ⟨b⟩⟩ := exists_iso_level₂ X Y
    obtain ⟨j, h, g, hg⟩ := h i x y (T.map a.hom ≫ ψ ≫ T.map b.inv)
    refine ⟨a.inv ≫ (pushIso F h).inv.app x ≫ (level F j).map g ≫ (pushIso F h).hom.app y ≫ b.hom,
      ?_⟩
    have e : T.map ((pushIso F h).hom.app x) ≫ T.map a.hom ≫ T.map (a.inv ≫
        (pushIso F h).inv.app x ≫ (level F j).map g ≫ (pushIso F h).hom.app y ≫ b.hom) =
          T.map ((pushIso F h).hom.app x) ≫ T.map a.hom ≫ ψ := by
      have h₁ : (pushIso F h).hom.app x ≫ a.hom ≫ a.inv ≫ (pushIso F h).inv.app x ≫
          (level F j).map g ≫ (pushIso F h).hom.app y ≫ b.hom =
            (level F j).map g ≫ (pushIso F h).hom.app y ≫ b.hom := by simp
      have h₂ {X₀ X₁ X₂ Y₀ Y₁ Y₂ : E} {p : X₂ ⟶ X₁} {a : X₁ ⟶ X₀} {ψ : X₀ ⟶ Y₀} {b' : Y₀ ⟶ Y₁}
          {b : Y₁ ⟶ Y₀} {g : X₂ ⟶ Y₂} {q : Y₂ ⟶ Y₁} (hg : p ≫ a ≫ ψ ≫ b' = g ≫ q)
          (hb : b' ≫ b = 𝟙 Y₀) : g ≫ q ≫ b = p ≫ a ≫ ψ := by
        rw [← reassoc_of% hg, hb, Category.comp_id]
      rw [← T.map_comp, ← T.map_comp, h₁, T.map_comp, T.map_comp]
      exact h₂ hg (by rw [← T.map_comp, b.inv_hom_id, T.map_id])
    exact (cancel_epi (T.map a.hom)).1 ((cancel_epi (T.map ((pushIso F h).hom.app x))).1 e)

end Functor

section Cocone

variable {I : Type w} [Preorder I] {F : LocallyDiscrete I ⥤ᵖ Cat.{w, w}} {E : Cat.{w, w}}
  (τ : F ⟶ Bicolimit.constant (LocallyDiscrete I) E)

/-- The functor of a cocone from a member of the system. -/
abbrev leg (i : I) : F.obj ⟨i⟩ ⥤ E :=
  (τ.app ⟨i⟩).toFunctor

/-- The functors of a cocone are compatible with the transitions. -/
def legIso {i j : I} (h : i ≤ j) : push F h ⋙ leg τ j ≅ leg τ i :=
  Cat.Hom.toNatIso (τ.naturality (homOfLE h).toLoc)

variable {τ} {f : Cat.of (PseudoColimit F) ⟶ E}
  (e : PseudoColimit.cocone F ≫ (Bicolimit.constantMap (LocallyDiscrete I) _ E).obj f ≅ τ)

/-- The functors of a cocone are the composites of those to the colimit with the functor that
factors the cocone. -/
def factorIso (i : I) : level F i ⋙ f.toFunctor ≅ leg τ i where
  hom := (e.hom.as.app ⟨i⟩).toNatTrans
  inv := (e.inv.as.app ⟨i⟩).toNatTrans
  hom_inv_id := congrArg (fun Γ => (Γ.as.app ⟨i⟩).toNatTrans) e.hom_inv_id
  inv_hom_id := congrArg (fun Γ => (Γ.as.app ⟨i⟩).toNatTrans) e.inv_hom_id

/-- They are so compatibly with the transitions. -/
theorem factorIso_push {i j : I} (h : i ≤ j) (x : F.obj ⟨i⟩) :
    (factorIso e j).hom.app ((push F h).obj x) ≫ (legIso τ h).hom.app x =
      f.toFunctor.map ((pushIso F h).hom.app x) ≫ (factorIso e i).hom.app x := by
  have := congrArg (fun η => η.toNatTrans.app x) (e.hom.as.naturality (homOfLE h).toLoc)
  exact this.trans (congrArg (· ≫ (factorIso e i).hom.app x)
    (PseudoColimit.cocone_comp_naturality f (homOfLE h) x))

variable [IsDirected I (· ≤ ·)]

variable (τ) in
/-- **When a cocone of a directed system of categories is a colimit.**  It is one if and only if
each object comes from a member of the system, morphisms of a member with the same image become
equal in a later member, and each morphism between images of objects of a member comes from a later
member. -/
theorem isBicolimit_iff : Bicolimit.IsBicolimit τ ↔
    (∀ z : E, ∃ (i : I) (x : F.obj ⟨i⟩), Nonempty ((leg τ i).obj x ≅ z)) ∧
    (∀ (i : I) (x y : F.obj ⟨i⟩) (g g' : x ⟶ y), (leg τ i).map g = (leg τ i).map g' →
      ∃ (j : I) (h : i ≤ j), (push F h).map g = (push F h).map g') ∧
    ∀ (i : I) (x y : F.obj ⟨i⟩) (ψ : (leg τ i).obj x ⟶ (leg τ i).obj y), ∃ (j : I) (h : i ≤ j)
      (g : (push F h).obj x ⟶ (push F h).obj y),
        (legIso τ h).hom.app x ≫ ψ = (leg τ j).map g ≫ (legIso τ h).hom.app y := by
  obtain ⟨f, ⟨e⟩⟩ := PseudoColimit.exists_comp_iso τ
  rw [isBicolimit_iff_isEquivalence (PseudoColimit.cocone F) f
    (PseudoColimit.isBicolimit_cocone F) e]
  have h₁ : f.toFunctor.EssSurj ↔
      ∀ z : E, ∃ (i : I) (x : F.obj ⟨i⟩), Nonempty ((leg τ i).obj x ≅ z) := by
    refine ⟨fun _ z => ?_, fun h => ⟨fun z => ?_⟩⟩
    · obtain ⟨i, x, ⟨a⟩⟩ := exists_iso_level F (f.toFunctor.objPreimage z)
      exact ⟨i, x, ⟨(factorIso e i).symm.app x ≪≫ f.toFunctor.mapIso a ≪≫
        f.toFunctor.objObjPreimageIso z⟩⟩
    · obtain ⟨i, x, ⟨a⟩⟩ := h z
      exact ⟨(level F i).obj x, ⟨(factorIso e i).app x ≪≫ a⟩⟩
  have h₂ : f.toFunctor.Faithful ↔ ∀ (i : I) (x y : F.obj ⟨i⟩) (g g' : x ⟶ y),
      (leg τ i).map g = (leg τ i).map g' →
        ∃ (j : I) (h : i ≤ j), (push F h).map g = (push F h).map g' := by
    refine (faithful_iff f.toFunctor).trans (forall_congr' fun i => forall_congr' fun x =>
      forall_congr' fun y => forall_congr' fun g => forall_congr' fun g' => imp_congr_left ?_)
    have h (k : x ⟶ y) := (factorIso e i).hom.naturality k
    rw [← cancel_epi ((factorIso e i).hom.app x), ← h, ← h, cancel_mono]
    rfl
  have h₃ : f.toFunctor.Full ↔ ∀ (i : I) (x y : F.obj ⟨i⟩)
      (ψ : (leg τ i).obj x ⟶ (leg τ i).obj y), ∃ (j : I) (h : i ≤ j)
        (g : (push F h).obj x ⟶ (push F h).obj y),
          (legIso τ h).hom.app x ≫ ψ = (leg τ j).map g ≫ (legIso τ h).hom.app y := by
    have k {A A' B B' X X' Y Y' : E} {p : A' ⟶ A} {q : B' ⟶ B} {m : A' ⟶ B'} {ψ' : A ⟶ B}
        {l : X' ⟶ X} {r : Y' ⟶ Y} {n : X' ⟶ Y'} {ψ : X ⟶ Y} {a : A ≅ X} {a' : A' ≅ X'} {b : B ≅ Y}
        {b' : B' ≅ Y'} (ha : a'.hom ≫ l = p ≫ a.hom) (hb : b'.hom ≫ r = q ≫ b.hom)
        (hm : m ≫ b'.hom = a'.hom ≫ n) (hψ : ψ' ≫ b.hom = a.hom ≫ ψ) :
        p ≫ ψ' = m ≫ q ↔ l ≫ ψ = n ≫ r := by
      rw [← cancel_epi a'.hom, reassoc_of% ha, ← hψ, ← reassoc_of% hm, hb, ← Category.assoc,
        ← Category.assoc m, cancel_mono]
    refine (full_iff f.toFunctor).trans (forall_congr' fun i => forall_congr' fun x =>
      forall_congr' fun y => ?_)
    have (ψ' : f.toFunctor.obj ((level F i).obj x) ⟶ f.toFunctor.obj ((level F i).obj y))
        (ψ : (leg τ i).obj x ⟶ (leg τ i).obj y)
        (hψ : ψ' ≫ (factorIso e i).hom.app y = (factorIso e i).hom.app x ≫ ψ) (j : I) (h : i ≤ j)
        (g : (push F h).obj x ⟶ (push F h).obj y) :=
      k (a := (factorIso e i).app x) (a' := (factorIso e j).app _) (b := (factorIso e i).app y)
        (b' := (factorIso e j).app _) (factorIso_push e h x) (factorIso_push e h y)
        ((factorIso e j).hom.naturality g) hψ
    refine ⟨fun H ψ => ?_, fun H ψ' => ?_⟩
    · obtain ⟨j, h, g, hg⟩ := H ((factorIso e i).hom.app x ≫ ψ ≫ (factorIso e i).inv.app y)
      exact ⟨j, h, g, (this _ ψ (by simp) j h g).1 hg⟩
    · obtain ⟨j, h, g, hg⟩ := H ((factorIso e i).inv.app x ≫ ψ' ≫ (factorIso e i).hom.app y)
      exact ⟨j, h, g, (this ψ' _ (by simp) j h g).2 hg⟩
  rw [← h₁, ← h₂, ← h₃]
  exact ⟨fun h => ⟨h.essSurj, h.faithful, h.full⟩, fun ⟨h, h', h''⟩ => ⟨h', h'', h⟩⟩

end Cocone

end ComplementaryLemmas.DirectedPseudoColimit
