/-
Iterated cones of complexes in one degree.
-/
import Canon.Lemmas.Algebra.Homology.IteratedCone
import Canon.Lemmas.Algebra.Homology.SingleDegree
import Mathlib.Algebra.Homology.Embedding.Restriction
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The cube of an iterated cone

An iterated cone of modules placed in one degree is the complex of a cube: in each degree the
modules at the vertices of one height, with the images of the maps along the edges, up to signs,
as differential.

## Main definitions and results

* `CochainComplex.ConeProgram.diff`, `CochainComplex.ConeProgram.embed`
* `CochainComplex.ConeProgram.exists_cubeComplex`
-/

open CategoryTheory Category Limits CochainComplex.HomComplex

noncomputable section

universe v u v' u'

namespace CochainComplex.ConeProgram

variable {I : Type*} {M : I → Type u} [∀ i, Category.{v} (M i)] [∀ i, Abelian (M i)]

instance instFintypeStates : ∀ {i : I} (p : ConeProgram M i), Fintype p.States
  | _, start _ _ => inferInstanceAs (Fintype Unit)
  | _, step _ p => instFintypeStates p
  | _, cross _ p => @instFintypeProd _ Bool (instFintypeStates p) _

instance instDecidableEqStates : ∀ {i : I} (p : ConeProgram M i), DecidableEq p.States
  | _, start _ _ => inferInstanceAs (DecidableEq Unit)
  | _, step _ p => instDecidableEqStates p
  | _, cross _ p => @instDecidableEqProd _ Bool (instDecidableEqStates p) _

theorem height_le : ∀ {i : I} (p : ConeProgram M i) (s : p.States), p.height s ≤ p.count
  | _, start _ _, _ => le_rfl
  | _, step _ p, s => height_le p s
  | _, cross _ p, s => Nat.add_le_add (height_le p s.1) (Bool.toNat_le _)

/-- The differential between two vertices after one more crossing. -/
def crossDiff {i : I} (k : CrossingFunctors M i) {S : Type} [DecidableEq S]
    (X : S → CochainComplex (M i) ℤ) (d : ∀ s t, X s ⟶ X t) :
    ∀ s t : S × Bool, (bif s.2 then k.snd else k.fst).obj (X s.1) ⟶
      (bif t.2 then k.snd else k.fst).obj (X t.1)
  | (s, false), (t, false) => -k.fst.map (d s t)
  | (s, false), (t, true) =>
    if h : s = t then k.edge.app (X s) ≫ eqToHom (congrArg (k.snd.obj <| X ·) h) else 0
  | (_, true), (_, false) => 0
  | (s, true), (t, true) => k.snd.map (d s t)

/-- The differential between two vertices. -/
def diff : ∀ {i : I} (p : ConeProgram M i) (s t : p.States), p.vertex s ⟶ p.vertex t
  | _, start _ _, _, _ => 0
  | _, step Φ p, s, t => Φ.map (p.diff s t)
  | _, cross k p, s, t => crossDiff k p.vertex p.diff s t

variable {R : Type*} [Ring R] (c : ℤ)

/-- The values of a functor placed in degree `c`. -/
abbrev inDegree {i : I} (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) :
    CochainComplex (M i) ℤ ⥤ CochainComplex (ModuleCat.{v'} R) ℤ :=
  G ⋙ HomologicalComplex.single _ _ c

/-- The coordinate of a module placed in degree `c`, zero in the other degrees. -/
def singleCoord (A : ModuleCat.{v'} R) (n : ℤ) :
    ((HomologicalComplex.single (ModuleCat.{v'} R) (ComplexShape.up ℤ) c).obj A).X n →ₗ[R] A :=
  if h : n = c then (HomologicalComplex.singleObjXIsoOfEq _ c A n h).hom.hom else 0

theorem singleCoord_naturality {A B : ModuleCat.{v'} R} (f : A ⟶ B) (n : ℤ)
    (x : ((HomologicalComplex.single (ModuleCat.{v'} R) (ComplexShape.up ℤ) c).obj A).X n) :
    singleCoord c B n
      ((((HomologicalComplex.single _ (ComplexShape.up ℤ) c).map f).f n).hom x) =
        f.hom (singleCoord c A n x) := by
  unfold singleCoord
  split_ifs with h
  · subst h
    have h₁ := HomologicalComplex.single_map_f_self (V := ModuleCat.{v'} R)
      (c := ComplexShape.up ℤ) (j := n) f
    rw [h₁]
    simp [HomologicalComplex.singleObjXSelf]
  · simp

theorem singleCoord_injective (A : ModuleCat.{v'} R) (n : ℤ) :
    Function.Injective (singleCoord c A n) := by
  unfold singleCoord
  split_ifs with h
  · exact (HomologicalComplex.singleObjXIsoOfEq _ c A n h).toLinearEquiv.injective
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) c A n h)
    exact fun x y _ => Subsingleton.elim x y

theorem range_singleCoord (A : ModuleCat.{v'} R) (n : ℤ) (y : A) :
    y ∈ LinearMap.range (singleCoord c A n) ↔ (c ≠ n → y = 0) := by
  unfold singleCoord
  split_ifs with h
  · exact ⟨fun _ h' => absurd h.symm h',
      fun _ => (HomologicalComplex.singleObjXIsoOfEq _ c A n h).toLinearEquiv.surjective y⟩
  · rw [LinearMap.range_zero, Submodule.mem_bot]
    exact ⟨fun h' _ => h', fun h' => h' (Ne.symm h)⟩

/-- The map of iterated cones along the square of a crossing. -/
abbrev edgeMap (A : Type u') [Category.{v'} A] [Abelian A] {i : I} (k : CrossingFunctors M i)
    (p : ConeProgram M i) (Ψ : CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ) :
    (iteratedCone A p).obj (k.fst ⋙ Ψ) ⟶ (iteratedCone A p).obj (k.snd ⋙ Ψ) :=
  (iteratedCone A p).map
    (((Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map k.edge).app Ψ)

/-- The coordinates at the vertices of an element of the iterated cone. -/
def embed : ∀ {i : I} (p : ConeProgram M i) (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) (n : ℤ),
    ((iteratedCone _ p).obj (inDegree c G)).X n →ₗ[R] ∀ s : p.States, G.obj (p.vertex s)
  | _, start _ O, G, n => LinearMap.pi fun _ => singleCoord c (G.obj O) n
  | _, step Φ p, G, n => embed p (Φ ⋙ G) n
  | _, cross k p, G, n =>
    LinearMap.pi fun s : p.States × Bool => match s with
      | (t, false) => LinearMap.proj t ∘ₗ embed p (k.fst ⋙ G) (n + 1) ∘ₗ
          ((mappingCone.fst (edgeMap _ k p (inDegree c G))).1.v n (n + 1) rfl).hom
      | (t, true) => LinearMap.proj t ∘ₗ embed p (k.snd ⋙ G) n ∘ₗ
          ((mappingCone.snd (edgeMap _ k p (inDegree c G))).v n n (add_zero n)).hom

variable {c}

theorem mappingCone_map_f_fst {A : Type u'} [Category.{v'} A] [Abelian A]
    {K L K' L' : CochainComplex A ℤ} {φ : K ⟶ L} {φ' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L')
    (h : φ ≫ b = a ≫ φ') (n : ℤ) :
    (mappingCone.map φ φ' a b h).f n ≫ (mappingCone.fst φ').1.v n (n + 1) rfl =
      (mappingCone.fst φ).1.v n (n + 1) rfl ≫ a.f (n + 1) :=
  mappingCone.ext_from φ (n + 1) n rfl (by simp [mappingCone.map]) (by simp [mappingCone.map])

theorem mappingCone_map_f_snd {A : Type u'} [Category.{v'} A] [Abelian A]
    {K L K' L' : CochainComplex A ℤ} {φ : K ⟶ L} {φ' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L')
    (h : φ ≫ b = a ≫ φ') (n : ℤ) :
    (mappingCone.map φ φ' a b h).f n ≫ (mappingCone.snd φ').v n n (add_zero n) =
      (mappingCone.snd φ).v n n (add_zero n) ≫ b.f n :=
  mappingCone.ext_from φ (n + 1) n rfl (by simp [mappingCone.map]) (by simp [mappingCone.map])

/-- The coordinates are natural in the functor. -/
theorem embed_map : ∀ {i : I} (p : ConeProgram M i)
    {G G' : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R} (β : G ⟶ G') (n : ℤ)
    (x : ((iteratedCone _ p).obj (inDegree c G)).X n) (s : p.States),
    embed c p G' n
      ((((iteratedCone (ModuleCat.{v'} R) p).map
        (Functor.whiskerRight β (HomologicalComplex.single _ (ComplexShape.up ℤ) c))).f n).hom x) s =
      (β.app (p.vertex s)).hom (embed c p G n x s)
  | _, start _ O, G, G', β, n, x, _ => singleCoord_naturality c (β.app O) n x
  | _, step Φ p, G, G', β, n, x, s => embed_map p (Functor.whiskerLeft Φ β) n x s
  | _, cross k p, G, G', β, n, x, s => by
    obtain ⟨t, _ | _⟩ := (s : p.States × Bool)
    · refine Eq.trans ?_ (embed_map p (Functor.whiskerLeft k.fst β) (n + 1) _ t)
      exact congrArg (fun y => embed c p (k.fst ⋙ G') (n + 1) y t)
        (ConcreteCategory.congr_hom (mappingCone_map_f_fst
          (φ := edgeMap _ k p (inDegree c G)) (φ' := edgeMap _ k p (inDegree c G')) _ _
          ((Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map k.edge)
            (iteratedCone _ p)).naturality (Functor.whiskerRight β _)).symm n) x)
    · refine Eq.trans ?_ (embed_map p (Functor.whiskerLeft k.snd β) n _ t)
      exact congrArg (fun y => embed c p (k.snd ⋙ G') n y t)
        (ConcreteCategory.congr_hom (mappingCone_map_f_snd
          (φ := edgeMap _ k p (inDegree c G)) (φ' := edgeMap _ k p (inDegree c G')) _ _
          ((Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map k.edge)
            (iteratedCone _ p)).naturality (Functor.whiskerRight β _)).symm n) x)

theorem embed_cross_fst {i : I} (k : CrossingFunctors M i) (p : ConeProgram M i)
    (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) (n : ℤ)
    (x : ((iteratedCone _ (cross k p)).obj (inDegree c G)).X n) (t : p.States) :
    embed c (cross k p) G n x (t, false) = embed c p (k.fst ⋙ G) (n + 1)
      (((mappingCone.fst (edgeMap _ k p (inDegree c G))).1.v n (n + 1) rfl).hom x) t :=
  rfl

theorem embed_cross_snd {i : I} (k : CrossingFunctors M i) (p : ConeProgram M i)
    (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) (n : ℤ)
    (x : ((iteratedCone _ (cross k p)).obj (inDegree c G)).X n) (t : p.States) :
    embed c (cross k p) G n x (t, true) = embed c p (k.snd ⋙ G) n
      (((mappingCone.snd (edgeMap _ k p (inDegree c G))).v n n (add_zero n)).hom x) t :=
  rfl

/-- **The differential is that of the cube.** -/
theorem embed_d : ∀ {i : I} {p : ConeProgram M i}, p.IsExact →
    ∀ (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) [G.Additive] (n : ℤ)
      (x : ((iteratedCone _ p).obj (inDegree c G)).X n) (t : p.States),
      embed c p G (n + 1) ((((iteratedCone _ p).obj (inDegree c G)).d n (n + 1)).hom x) t =
        ∑ s : p.States, (G.map (p.diff s t)).hom (embed c p G n x s)
  | _, _, .start i O, G, _, n, x, t => by
    have h : ((iteratedCone _ (start (M := M) i O)).obj (inDegree c G)).d n (n + 1) = 0 := rfl
    simp [h, diff]
  | _, _, .step (Φ := Φ) hΦ hp, G, _, n, x, t => by
    have := hΦ.additive
    exact embed_d hp (Φ ⋙ G) n x t
  | _, _, .cross (c := k) (p := p) hf hs _ _ _ hp, G, _, n, x, t => by
    have := hf.additive
    have := hs.additive
    obtain ⟨t, b⟩ := (t : p.States × Bool)
    let φ := edgeMap _ k p (inDegree c G)
    let xa : ((iteratedCone _ p).obj (inDegree c (k.fst ⋙ G))).X (n + 1) :=
      ((mappingCone.fst φ).1.v n (n + 1) rfl).hom x
    let xb : ((iteratedCone _ p).obj (inDegree c (k.snd ⋙ G))).X n :=
      ((mappingCone.snd φ).v n n (add_zero n)).hom x
    let ya (s : p.States) : G.obj (k.fst.obj (p.vertex s)) := embed c p (k.fst ⋙ G) (n + 1) xa s
    let yb (s : p.States) : G.obj (k.snd.obj (p.vertex s)) := embed c p (k.snd ⋙ G) n xb s
    refine Eq.trans ?_ (Fintype.sum_prod_type (fun s : p.States × Bool =>
      (G.map (crossDiff k p.vertex p.diff s (t, b))).hom (embed c (cross k p) G n x s))).symm
    simp only [Fintype.sum_bool]
    cases b
    · have e := embed_d hp (k.fst ⋙ G) (n + 1) xa t
      have hd : ((mappingCone.fst φ).1.v (n + 1) (n + 1 + 1) rfl).hom
            (((mappingCone φ).d n (n + 1)).hom x) =
          -((((iteratedCone _ p).obj (inDegree c (k.fst ⋙ G))).d (n + 1) (n + 1 + 1)).hom xa) := by
        exact ConcreteCategory.congr_hom
          (mappingCone.d_fst_v φ n (n + 1) (n + 1 + 1) rfl rfl) x
      refine (congrArg (fun y => embed c p (k.fst ⋙ G) (n + 1 + 1) y t) hd).trans ?_
      show embed c p (k.fst ⋙ G) (n + 1 + 1) (-_) t = ∑ s : p.States,
        ((G.map (0 : k.snd.obj (p.vertex s) ⟶ k.fst.obj (p.vertex t))).hom (yb s) +
          (G.map (-k.fst.map (p.diff s t))).hom (ya s))
      rw [map_neg, Pi.neg_apply, e, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [ya]
    · have e := embed_d hp (k.snd ⋙ G) n xb t
      have eβ := embed_map p (c := c) (Functor.whiskerRight k.edge G) (n + 1) xa t
      let α (s : p.States) : k.fst.obj (p.vertex s) ⟶ k.snd.obj (p.vertex t) :=
        crossDiff k p.vertex p.diff (s, false) (t, true)
      let za : ((iteratedCone _ p).obj (inDegree c (k.snd ⋙ G))).X (n + 1) := (φ.f (n + 1)).hom xa
      have hd : ((mappingCone.snd φ).v (n + 1) (n + 1) (add_zero _)).hom
            (((mappingCone φ).d n (n + 1)).hom x) = za +
            (((iteratedCone _ p).obj (inDegree c (k.snd ⋙ G))).d n (n + 1)).hom xb :=
        ConcreteCategory.congr_hom (mappingCone.d_snd_v φ n (n + 1) rfl) x
      refine (congrArg (fun y => embed c p (k.snd ⋙ G) (n + 1) y t) hd).trans ?_
      show embed c p (k.snd ⋙ G) (n + 1) (_ + _) t = ∑ s : p.States,
        ((G.map (k.snd.map (p.diff s t))).hom (yb s) +
          (G.map (α s)).hom (ya s))
      rw [map_add, Pi.add_apply]
      refine (congrArg₂ (fun u v : G.obj (k.snd.obj (p.vertex t)) => u + v) eβ e).trans ?_
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      rw [Finset.sum_eq_single t]
      · simp [α, crossDiff, ya]
      · intro s _ hst
        simp [α, crossDiff, hst]
      · simp

/-- An element of a cone is given by its two components. -/
theorem mappingCone_components {K L : CochainComplex (ModuleCat.{v'} R) ℤ} (φ : K ⟶ L) (n : ℤ) :
    (∀ x y : (mappingCone φ).X n,
      ((mappingCone.fst φ).1.v n (n + 1) rfl).hom x =
        ((mappingCone.fst φ).1.v n (n + 1) rfl).hom y →
      ((mappingCone.snd φ).v n n (add_zero n)).hom x =
        ((mappingCone.snd φ).v n n (add_zero n)).hom y → x = y) ∧
    ∀ (a : K.X (n + 1)) (b : L.X n), ∃ x : (mappingCone φ).X n,
      ((mappingCone.fst φ).1.v n (n + 1) rfl).hom x = a ∧
        ((mappingCone.snd φ).v n n (add_zero n)).hom x = b := by
  refine ⟨fun x y h₁ h₂ => ?_, fun a b => ⟨((mappingCone.inl φ).v (n + 1) n (by omega)).hom a +
    ((mappingCone.inr φ).f n).hom b, ?_, ?_⟩⟩
  · have hid := ModuleCat.hom_ext_iff.1 (mappingCone.id_X φ n (n + 1) rfl)
    have hx := LinearMap.congr_fun hid x
    have hy := LinearMap.congr_fun hid y
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [h₁, h₂] at hx
    exact hx.symm.trans hy
  · have e₁ := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.1 (mappingCone.inl_v_fst_v φ (n + 1) n (by omega))) a
    have e₂ := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.1 (mappingCone.inr_f_fst_v φ n (n + 1) rfl)) b
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) e₁ e₂).trans (add_zero a))
  · have e₁ := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.1 (mappingCone.inl_v_snd_v φ (n + 1) n (by omega))) a
    have e₂ := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.1 (mappingCone.inr_f_snd_v φ n)) b
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) e₁ e₂).trans (zero_add b))

/-- The coordinates determine an element. -/
theorem embed_injective : ∀ {i : I} (p : ConeProgram M i)
    (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) (n : ℤ),
    Function.Injective (embed c p G n)
  | _, start _ O, G, n => fun _ _ hxy => singleCoord_injective c (G.obj O) n (congrFun hxy ())
  | _, step Φ p, G, n => embed_injective p (Φ ⋙ G) n
  | _, cross k p, G, n => by
    intro x y hxy
    let φ := edgeMap _ k p (inDegree c G)
    have h₁ : ((mappingCone.fst φ).1.v n (n + 1) rfl).hom x =
        ((mappingCone.fst φ).1.v n (n + 1) rfl).hom y :=
      embed_injective p (k.fst ⋙ G) (n + 1) (funext fun t => congrFun hxy (t, false))
    have h₂ : ((mappingCone.snd φ).v n n (add_zero n)).hom x =
        ((mappingCone.snd φ).v n n (add_zero n)).hom y :=
      embed_injective p (k.snd ⋙ G) n (funext fun t => congrFun hxy (t, true))
    exact (mappingCone_components φ n).1 x y h₁ h₂

/-- The coordinates are the families supported at one height. -/
theorem mem_range_embed : ∀ {i : I} (p : ConeProgram M i)
    (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) (n : ℤ) (f : ∀ s, G.obj (p.vertex s)),
    f ∈ LinearMap.range (embed c p G n) ↔
      ∀ s, (p.height s : ℤ) + c ≠ n + p.count → f s = 0
  | _, start _ O, G, n, f => by
    refine Iff.trans ?_ ((range_singleCoord c (G.obj O) n (f ())).trans ?_)
    · exact ⟨fun ⟨x, hx⟩ => ⟨x, congrFun hx ()⟩, fun ⟨x, hx⟩ => ⟨x, funext fun _ => hx⟩⟩
    · exact ⟨fun h _ hs => h (by simpa [height, count] using hs),
        fun h hn => h () (by simpa [height, count] using hn)⟩
  | _, step Φ p, G, n, f => mem_range_embed p (Φ ⋙ G) n f
  | _, cross k p, G, n, f => by
    let φ := edgeMap _ k p (inDegree c G)
    have iff₁ := mem_range_embed p (k.fst ⋙ G) (n + 1) fun t => f (t, false)
    have iff₂ := mem_range_embed p (k.snd ⋙ G) n fun t => f (t, true)
    constructor
    · rintro ⟨x, rfl⟩ s hs
      obtain ⟨t, _ | _⟩ := (s : p.States × Bool)
      · exact iff₁.1 ⟨_, rfl⟩ t (by simp [height, count] at hs; omega)
      · exact iff₂.1 ⟨_, rfl⟩ t (by simp [height, count] at hs; omega)
    · intro hf
      obtain ⟨xa, ha⟩ := iff₁.2 fun t ht => hf (t, false) (by simp [height, count]; omega)
      obtain ⟨xb, hb⟩ := iff₂.2 fun t ht => hf (t, true) (by simp [height, count]; omega)
      obtain ⟨x, hxa, hxb⟩ := (mappingCone_components φ n).2 xa xb
      refine ⟨x, funext fun s => ?_⟩
      obtain ⟨t, _ | _⟩ := (s : p.States × Bool)
      · exact (congrArg (fun y => embed c p (k.fst ⋙ G) (n + 1) y t) hxa).trans (congrFun ha t)
      · exact (congrArg (fun y => embed c p (k.snd ⋙ G) n y t) hxb).trans (congrFun hb t)

/-- The homology of a complex that begins in degree `n₀` is that of its part from there on. -/
theorem nonempty_homology_restriction_iso {A : Type u'} [Category.{v'} A] [Abelian A]
    (K : CochainComplex A ℤ) {n₀ : ℤ} (hK : IsZero (K.X (n₀ - 1))) (a : ℕ) :
    Nonempty (K.homology (n₀ + a) ≅
      (K.restriction (ComplexShape.embeddingUpIntGE n₀)).homology a) := by
  let E := ComplexShape.embeddingUpIntGE n₀
  match a with
  | 0 =>
    let τ : (K.restriction E).sc' 0 0 1 ⟶ K.sc' (n₀ - 1) (n₀ + (0 : ℕ)) (n₀ + (1 : ℕ)) :=
      { τ₁ := 0
        τ₂ := 𝟙 (K.X (n₀ + (0 : ℕ)))
        τ₃ := 𝟙 (K.X (n₀ + (1 : ℕ)))
        comm₁₂ := (zero_comp).trans (by simp [E]; exact zero_comp.symm)
        comm₂₃ := (id_comp _).trans (comp_id _).symm }
    have : Epi τ.τ₁ := ⟨fun g h _ => hK.eq_of_src g h⟩
    have : IsIso τ.τ₂ := IsIso.id _
    have : Mono τ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    have := ShortComplex.quasiIso_of_epi_of_isIso_of_mono τ
    exact ⟨K.homologyIsoSc' (n₀ - 1) _ _ (by simp) (by simp) ≪≫
      (asIso (ShortComplex.homologyMap τ)).symm ≪≫
      ((K.restriction E).homologyIsoSc' 0 0 1 (by simp) (by simp)).symm⟩
  | a + 1 =>
    exact ⟨(K.restrictionHomologyIso E a (a + 1) (a + 2) (by simp) (by simp) (i' := n₀ + a)
      (j' := n₀ + (a + 1 : ℕ)) (k' := n₀ + (a + 2 : ℕ)) rfl rfl rfl (by simp; omega)
      (by simp; omega)).symm⟩

/-- **The value at an exact functor with homology in one degree at the vertices** is the iterated
cone of these homologies. -/
theorem nonempty_homology_result_iso {i : I} {p : ConeProgram M i} (hp : p.IsExact)
    {Ψ : CochainComplex (M i) ℤ ⥤ CochainComplex (ModuleCat.{v'} R) ℤ}
    (hΨ : IsExactOnComplexes Ψ) (c : ℤ)
    (h : ∀ s n, n ≠ c → (Ψ.obj (p.vertex s)).ExactAt n) (n : ℤ) :
    Nonempty ((Ψ.obj p.result).homology n ≅ ((iteratedCone _ p).obj
      (inDegree c (Ψ ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) c))).homology n) := by
  let T := truncLEAt (ModuleCat.{v'} R) c
  let α : Ψ ⋙ T ⟶ Ψ ⋙ 𝟭 _ :=
    Functor.whiskerLeft Ψ ((ComplexShape.embeddingUpIntLE c).ιTruncLENatTrans _)
  let β : Ψ ⋙ T ⟶ Ψ ⋙ singleHomology _ c := Functor.whiskerLeft Ψ (truncLEToSingle c)
  have := quasiIso_toResult (ModuleCat.{v'} R) hp hΨ
  have := quasiIso_toIteratedCone (ModuleCat.{v'} R) hp hΨ
  have : QuasiIso ((iteratedCone _ p).map α) :=
    quasiIso_iteratedCone_map _ p α fun s => (quasiIso_truncLEToSingle c (h s)).2
  have : QuasiIso ((iteratedCone _ p).map β) :=
    quasiIso_iteratedCone_map _ p β fun s => (quasiIso_truncLEToSingle c (h s)).1
  exact ⟨(isoOfQuasiIsoAt ((toResult _ p).app Ψ) n).symm ≪≫
    isoOfQuasiIsoAt ((toIteratedCone _ p).app Ψ) n ≪≫
    (isoOfQuasiIsoAt ((iteratedCone _ p).map α) n).symm ≪≫
    isoOfQuasiIsoAt ((iteratedCone _ p).map β) n⟩

/-- **The homology of an iterated cone in one degree is that of its cube**, cut down to maps of
given spaces at the states. -/
theorem exists_cubeComplex {i : I} {p : ConeProgram M i} (hp : p.IsExact)
    (G : CochainComplex (M i) ℤ ⥤ ModuleCat.{v'} R) [G.Additive] {S : Type*} [Fintype S]
    {V : S → Type v'} [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)] (π : p.States ≃ S)
    (h : S → ℤ) (hh : ∀ s, h (π s) = p.height s) (P : ∀ x, Submodule R (V x))
    (j : ∀ s, G.obj (p.vertex s) →ₗ[R] V (π s)) (hj : ∀ s, Function.Injective (j s))
    (hP : ∀ s, LinearMap.range (j s) = P (π s)) (d : ∀ x y, V x →ₗ[R] V y)
    (hd : ∀ s t v, d (π s) (π t) (j s v) = j t ((G.map (p.diff s t)).hom v)) :
    ∃ (C : CochainComplex (ModuleCat.{v'} R) ℕ)
      (e : ∀ n : ℕ, C.X n ≃ₗ[R]
        (Submodule.pi Set.univ fun x => if h x = n then P x else ⊥ : Submodule R (∀ x, V x))),
      (∀ (n : ℕ) (v : C.X n) y, (e (n + 1) ((C.d n (n + 1)).hom v) : ∀ x, V x) y =
        ∑ x, d x y ((e n v : ∀ x, V x) x)) ∧
      ∀ a : ℕ, Nonempty (((iteratedCone _ p).obj (inDegree c G)).homology
        (c - p.count + a) ≅ C.homology a) := by
  classical
  let K := (iteratedCone _ p).obj (inDegree c G)
  let E := ComplexShape.embeddingUpIntGE (c - p.count)
  let J : (∀ s, G.obj (p.vertex s)) →ₗ[R] ∀ x, V x :=
    (LinearEquiv.piCongrLeft R V π).toLinearMap ∘ₗ
      LinearMap.pi fun s => j s ∘ₗ LinearMap.proj s
  have hJ (f : ∀ s, G.obj (p.vertex s)) (s : p.States) : J f (π s) = j s (f s) :=
    Equiv.piCongrLeft_apply_apply (P := V) π (fun s => j s (f s)) s
  have hJi : Function.Injective J := fun f g hfg => funext fun s =>
    hj s (by rw [← hJ, ← hJ, hfg])
  let L (n : ℕ) : (K.restriction E).X n →ₗ[R] ∀ x, V x := J ∘ₗ embed c p G (E.f n)
  have hL (n : ℕ) : LinearMap.range (L n) =
      Submodule.pi Set.univ fun x => if h x = n then P x else ⊥ := by
    ext f
    show f ∈ LinearMap.range (J ∘ₗ embed c p G (E.f n)) ↔ _
    rw [LinearMap.range_comp, Submodule.mem_map, Submodule.mem_pi]
    constructor
    · rintro ⟨g, hg, rfl⟩ x -
      obtain ⟨s, rfl⟩ := π.surjective x
      rw [hJ]
      split_ifs with hs
      · exact hP s ▸ ⟨_, rfl⟩
      · rw [(mem_range_embed p G _ g).1 hg s (by simp [E, hh] at hs ⊢; omega), map_zero]
        exact zero_mem _
    · intro hf
      have hs (s : p.States) : f (π s) ∈ LinearMap.range (j s) := by
        have := hf (π s) trivial
        rw [hP s]
        split_ifs at this with hs
        · exact this
        · rw [(Submodule.mem_bot R).1 this]
          exact zero_mem _
      choose g hg using hs
      refine ⟨g, (mem_range_embed p G _ g).2 fun s hs => hj s ?_, funext fun x => ?_⟩
      · have := hf (π s) trivial
        rw [if_neg (by simp [E, hh] at hs ⊢; omega), Submodule.mem_bot] at this
        rw [hg, this, map_zero]
      · obtain ⟨s, rfl⟩ := π.surjective x
        rw [hJ, hg]
  refine ⟨K.restriction E, fun n => (LinearEquiv.ofInjective (L n)
    (hJi.comp (embed_injective p G _))).trans (LinearEquiv.ofEq _ _ (hL n)), fun n v y => ?_,
    fun a => ?_⟩
  · obtain ⟨t, rfl⟩ := π.surjective y
    have key (m m' : ℤ) (hm : m' = m + 1) (x : K.X m) :
        J (embed c p G m' ((K.d m m').hom x)) (π t) =
          ∑ z, d z (π t) (J (embed c p G m x) z) := by
      subst hm
      rw [hJ, embed_d hp G m x t, map_sum, ← π.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hJ, hd]
    exact key _ _ (by simp [E]; omega) v
  · refine nonempty_homology_restriction_iso K ?_ a
    have : Subsingleton (K.X (c - p.count - 1)) := ⟨fun x y => embed_injective p G _ <| by
      have h0 (z : K.X (c - p.count - 1)) : embed c p G _ z = 0 := funext fun s =>
        (mem_range_embed p G _ _).1 ⟨z, rfl⟩ s (by omega)
      rw [h0, h0]⟩
    exact ModuleCat.isZero_of_subsingleton _

end CochainComplex.ConeProgram

end
