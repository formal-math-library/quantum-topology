import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Edges
import Canon.Lemmas.CobordismLow.ObjectPart

/-!
# The part of a symmetric monoidal complete 3-fold Segal space on a closed set of 1-morphisms

The points all of whose classes of 1-morphisms lie in a closed set form a symmetric monoidal
complete 3-fold Segal space, full in the higher morphisms.

## Main definitions and results

* `FusionFieldTheory.Dualizable.HasEdgesIn`: all classes of 1-morphisms of a point are in a set.
* `FusionFieldTheory.Dualizable.exists_part`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink
open CobordismLow.DimensionTwo.DualPart (isCompleteSegalSpace_of_componentInclusion)

namespace FusionFieldTheory.Dualizable

/-- An edge with a given first entry and the other entries of another one. -/
def withFirst {K : Fin 3 → SimplexCategory} (θ : ⦋1⦌ ⟶ K 0) (v : edgeIndex ⟶ K) : edgeIndex ⟶ K :=
  fun j => match j with
    | ⟨0, _⟩ => θ
    | ⟨1, _⟩ => v 1
    | ⟨2, _⟩ => v 2

/-- Morphisms of indices of length three agree when all entries do. -/
theorem hom_three_ext {K L : Fin 3 → SimplexCategory} {f g : K ⟶ L} (h₀ : f 0 = g 0)
    (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) : f = g :=
  funext fun j => match j with
    | ⟨0, _⟩ => h₀
    | ⟨1, _⟩ => h₁
    | ⟨2, _⟩ => h₂

/-- An edge factors through an operator when each entry does. -/
theorem exists_edge_factor {L K : Fin 3 → SimplexCategory} (f : L ⟶ K) (v : edgeIndex ⟶ K)
    (h : ∀ j, ∃ w : edgeIndex j ⟶ L j, w ≫ f j = v j) : ∃ v', v' ≫ f = v := by
  choose w hw using h
  exact ⟨w, funext hw⟩

/-- An edge of a level of a slice in the first direction factors through an operator there when
its first entry does. -/
theorem exists_edge_factor_zero {k : Fin 3 → SimplexCategory} {a b : SimplexCategory} (f : a ⟶ b)
    (v : edgeIndex ⟶ (sliceFunctor (0 : Fin 3) k).obj b) (θ : ⦋1⦌ ⟶ a) (h : θ ≫ f = v 0) :
    ∃ v', v' ≫ (sliceFunctor (0 : Fin 3) k).map f = v :=
  exists_edge_factor _ v fun j => match j with
    | ⟨0, _⟩ => ⟨θ, h⟩
    | ⟨1, _⟩ => ⟨v 1, Category.comp_id (v 1)⟩
    | ⟨2, _⟩ => ⟨v 2, Category.comp_id (v 2)⟩

/-- An edge of a level of a slice in a later direction factors through any family covering the
vertices of the simplex. -/
theorem exists_edge_factor_succ {i : Fin 3} (hi : i ≠ 0) (k : Fin 3 → SimplexCategory)
    {b : SimplexCategory} {T : Type} {a : T → SimplexCategory} (f : ∀ t, a t ⟶ b)
    (hf : ∀ x : ⦋0⦌ ⟶ b, ∃ t w, w ≫ f t = x) (v : edgeIndex ⟶ (sliceFunctor i k).obj b) :
    ∃ t v', v' ≫ (sliceFunctor i k).map (f t) = v := by
  have hc : edgeIndex i = ⦋0⦌ := match i, hi with
    | ⟨1, _⟩, _ => rfl
    | ⟨2, _⟩, _ => rfl
  have key : ∀ (c : SimplexCategory), c = ⦋0⦌ → ∀ G : SimplexCategory ⥤ SimplexCategory,
      G = 𝟭 SimplexCategory → ∀ x : c ⟶ G.obj b, ∃ t w, w ≫ G.map (f t) = x := by
    rintro _ rfl _ rfl x
    exact hf x
  obtain ⟨t, w, hw⟩ := key _ hc _ (if_pos rfl) (v i)
  refine ⟨t, exists_edge_factor _ v fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    exact ⟨w, hw⟩
  · have hk : ∀ (c : SimplexCategory) (G : SimplexCategory ⥤ SimplexCategory),
        G = (Functor.const SimplexCategory).obj (k j) →
        ∀ x : c ⟶ G.obj b, ∃ w', w' ≫ G.map (f t) = x := by
      rintro c _ rfl x
      exact ⟨x, Category.comp_id x⟩
    exact hk _ _ (if_neg hj) (v j)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)}

/-- All classes of 1-morphisms of a point of a level are in the set. -/
def HasEdgesIn (F : Set (EdgeClasses A)) (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (z : ((A.obj m).obj K) _⦋0⦌) : Prop :=
  ∀ (g : m ⟶ (1 : ℕ)) (v : edgeIndex ⟶ K.unop), edgeClass g v z ∈ F

/-- A point has its classes in the set when every edge lies in a restriction that has. -/
theorem hasEdgesIn_of_cover {m : SegalGamma} {K : Fin 3 → SimplexCategory}
    (z : ((A.obj m).obj (op K)) _⦋0⦌)
    (h : ∀ v : edgeIndex ⟶ K, ∃ (L : Fin 3 → SimplexCategory) (f : L ⟶ K),
      HasEdgesIn F m (op L) (((A.obj m).map f.op).app (op ⦋0⦌) z) ∧ ∃ v', v' ≫ f = v) :
    HasEdgesIn F m (op K) z := by
  intro g v
  obtain ⟨L, f, hf, v', rfl⟩ := h v
  rw [← edgeClass_map]
  exact hf g v'

/-- Every vertex is the image of a vertex of the two halves of a simplex. -/
theorem exists_vertex_halves {p q : ℕ} (x : ⦋0⦌ ⟶ ⦋p + q⦌) :
    (∃ w, w ≫ SimplexCategory.subinterval (n := p + q) 0 p (by omega) = x) ∨
      ∃ w, w ≫ SimplexCategory.subinterval (n := p + q) p q le_rfl = x := by
  let r : Fin (p + q + 1) := x.toOrderHom 0
  rcases le_or_gt r.val p with hr | hr
  · exact .inl ⟨SimplexCategory.const ⦋0⦌ ⦋p⦌ ⟨r.val, Nat.lt_succ_of_le hr⟩,
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
        exact Fin.ext (Nat.add_zero _)))⟩
  · exact .inr ⟨SimplexCategory.const ⦋0⦌ ⦋q⦌ ⟨r.val - p, by
        have := r.isLt
        show _ < q + 1
        omega⟩,
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
        exact Fin.ext (Nat.sub_add_cancel hr.le)))⟩

variable (hF : IsClosedEdges F)

include hF in
/-- The long side of a triangle with short sides in the set is in the set. -/
theorem edgeClass_mem_of_triangle {m : SegalGamma} (g : m ⟶ (1 : ℕ))
    {K : Fin 3 → SimplexCategory} {a b c : Fin ((K 0).len + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (v : edgeIndex ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌)
    (h₁ : edgeClass g (withFirst (SimplexCategory.mkOfLe a b hab) v) z ∈ F)
    (h₂ : edgeClass g (withFirst (SimplexCategory.mkOfLe b c hbc) v) z ∈ F) :
    edgeClass g (withFirst (SimplexCategory.mkOfLe a c (hab.trans hbc)) v) z ∈ F := by
  let T : (cellIndexFunctor 1 3).obj (⦋2⦌, ⦋0⦌) ⟶ K := fun j => match j with
    | ⟨0, _⟩ => SimplexCategory.mkOfLeComp a b c hab hbc
    | ⟨1, _⟩ => v 1
    | ⟨2, _⟩ => v 2
  let s : levelPoint ((A.obj (1 : ℕ)).cells 1) 2 :=
    ((A.map g).app (op ((cellIndexFunctor 1 3).obj (⦋2⦌, ⦋0⦌)))).app (op ⦋0⦌)
      (((A.obj m).map T.op).app (op ⦋0⦌) z)
  have side : ∀ (i j : Fin 3) (φ : ⦋1⦌ ⟶ K 0),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ SimplexCategory.mkOfLeComp a b c hab hbc = φ →
      SSet.π₀.mk (edgeOf ((A.obj (1 : ℕ)).cells 1) s i j) = edgeClass g (withFirst φ v) z := by
    intro i j φ e
    let α : edgeIndex ⟶ (cellIndexFunctor 1 3).obj (⦋2⦌, ⦋0⦌) := (cellIndexFunctor 1 3).map
      ((SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))
    rw [show withFirst φ v = α ≫ T from
      hom_three_ext e.symm (Category.id_comp (v 1)).symm (Category.id_comp (v 2)).symm,
      ← edgeClass_map]
    exact congrArg SSet.π₀.mk
      (congrArg (fun t => t.app (op ⦋0⦌) (((A.obj m).map T.op).app (op ⦋0⦌) z))
        ((A.map g).naturality α.op)).symm
  have ext : ∀ (x y : Fin 3) (h : x ≤ y) (p q : Fin ((K 0).len + 1)) (hpq : p ≤ q),
      ![a, b, c] x = p → ![a, b, c] y = q →
      SimplexCategory.mkOfLe x (x ⊔ y) le_sup_left ≫ SimplexCategory.mkOfLeComp a b c hab hbc =
        SimplexCategory.mkOfLe p q hpq := by
    intro x y h p q hpq hx hy
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => ?_))
    have hval : ∀ i : Fin 3,
        (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom i = ![a, b, c] i := fun i => by
      fin_cases i <;> rfl
    match r with
    | 0 => exact (hval x).trans hx
    | 1 => exact (hval _).trans ((congrArg ![a, b, c] (sup_of_le_right h)).trans hy)
  rw [← side 0 2 _ (ext 0 2 (by decide) a c (hab.trans hbc) rfl rfl)]
  exact hF.comp s
    ((side 0 1 _ (ext 0 1 (by decide) a b hab rfl rfl)).symm ▸ h₁)
    ((side 1 2 _ (ext 1 2 (by decide) b c hbc rfl rfl)).symm ▸ h₂)

include hF in
/-- A point with its classes in the set up to `p` and from `p` on has all of them in the set. -/
theorem hasEdgesIn_of_halves {m : SegalGamma} {k : Fin 3 → SimplexCategory} {p q : ℕ}
    (z : ((A.obj m).obj (op ((sliceFunctor (0 : Fin 3) k).obj ⦋p + q⦌))) _⦋0⦌)
    (hp : HasEdgesIn F m _ (((A.obj m).map ((sliceFunctor (0 : Fin 3) k).map
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op).app (op ⦋0⦌) z))
    (hq : HasEdgesIn F m _ (((A.obj m).map ((sliceFunctor (0 : Fin 3) k).map
      (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op).app (op ⦋0⦌) z)) :
    HasEdgesIn F m _ z := by
  intro g v
  let K := (sliceFunctor (0 : Fin 3) k).obj ⦋p + q⦌
  have low : ∀ (a b : Fin (p + q + 1)) (hab : a ≤ b), b.val ≤ p →
      edgeClass g (withFirst (K := K) (SimplexCategory.mkOfLe a b hab) v) z ∈ F := by
    intro a b hab hb
    obtain ⟨v', hv'⟩ := exists_edge_factor_zero
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega))
      (withFirst (K := K) (SimplexCategory.mkOfLe a b hab) v)
      (SimplexCategory.mkOfLe (n := p) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => Fin.ext (Nat.add_zero _)
        | 1 => Fin.ext (Nat.add_zero _))))
    rw [← hv', ← edgeClass_map]
    exact hp g v'
  have high : ∀ (a b : Fin (p + q + 1)) (hab : a ≤ b), p ≤ a.val →
      edgeClass g (withFirst (K := K) (SimplexCategory.mkOfLe a b hab) v) z ∈ F := by
    intro a b hab ha
    have : a.val ≤ b.val := hab
    have := b.isLt
    obtain ⟨v', hv'⟩ := exists_edge_factor_zero
      (SimplexCategory.subinterval (n := p + q) p q le_rfl)
      (withFirst (K := K) (SimplexCategory.mkOfLe a b hab) v)
      (SimplexCategory.mkOfLe (n := q) ⟨a.val - p, by omega⟩ ⟨b.val - p, by omega⟩
        (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hab p)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => Fin.ext (Nat.sub_add_cancel ha)
        | 1 => Fin.ext (Nat.sub_add_cancel (ha.trans hab)))))
    rw [← hv', ← edgeClass_map]
    exact hq g v'
  let θ : ⦋1⦌ ⟶ ⦋p + q⦌ := v 0
  obtain ⟨i, j, hij, e⟩ : ∃ (i j : Fin (p + q + 1)) (h : i ≤ j),
      θ = SimplexCategory.mkOfLe i j h :=
    ⟨θ.toOrderHom 0, θ.toOrderHom 1, θ.toOrderHom.monotone (Fin.zero_le _),
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => rfl
        | 1 => rfl))⟩
  rw [show v = withFirst (K := K) (SimplexCategory.mkOfLe i j hij) v from
    hom_three_ext e rfl rfl]
  rcases le_or_gt j.val p with hj | hj
  · exact low i j hij hj
  rcases le_or_gt p i.val with hi | hi
  · exact high i j hij hi
  have hm : i ≤ (⟨p, by omega⟩ : Fin (p + q + 1)) ∧ (⟨p, by omega⟩ : Fin (p + q + 1)) ≤ j :=
    ⟨Fin.le_def.2 hi.le, Fin.le_def.2 hj.le⟩
  exact edgeClass_mem_of_triangle hF g (K := K) hm.1 hm.2 v z
    (low i _ hm.1 le_rfl) (high _ j hm.2 le_rfl)

variable (hA : IsSymmetricMonoidalComplete A)

include hA in
/-- The classes of 1-morphisms of an invertible arrow are those at its source. -/
theorem hasEdgesIn_of_isInvertible {m : SegalGamma} (k : Fin 3 → SimplexCategory)
    {e : (((A.obj m).slice 0 (zeroAfter 0 k)) _⦋1⦌) _⦋0⦌}
    (he : IsInvertible ((A.obj m).slice 0 (zeroAfter 0 k)) e)
    (hs : HasEdgesIn F m (op ((sliceFunctor (0 : Fin 3) (zeroAfter 0 k)).obj ⦋0⦌))
      (((A.obj m).map ((sliceFunctor (0 : Fin 3) (zeroAfter 0 k)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) e)) :
    HasEdgesIn F m (op ((sliceFunctor (0 : Fin 3) (zeroAfter 0 k)).obj ⦋1⦌)) e := by
  intro g v
  let S := sliceFunctor (0 : Fin 3) (zeroAfter 0 k)
  let e' := ((A.map g).app (op (S.obj ⦋1⦌))).app (op ⦋0⦌) e
  have he' : IsInvertible ((A.obj (1 : ℕ)).slice 0 (zeroAfter 0 k)) e' :=
    IsInvertible.map (Functor.whiskerLeft S.op (A.map g)) he
  obtain ⟨c, hc⟩ := ((hA.2 (1 : ℕ)).2.2 0 k).2.bijective_mapπ₀.2
    (SSet.π₀.mk (X := (invSpace ((A.obj (1 : ℕ)).slice 0 (zeroAfter 0 k)) : SSet.{0}))
      ⟨e', fun i => by
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
          CategoryTheory.Functor.map_id]
        exact he'⟩)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have h : SSet.π₀.mk (((A.obj (1 : ℕ)).map (S.map (SimplexCategory.σ (0 : Fin 1))).op).app
      (op ⦋0⦌) x) = SSet.π₀.mk e' := π₀_mk_app_eq (invSpace _).ι hc
  have same : ∀ w : edgeIndex ⟶ S.obj ⦋1⦌, edgeClass g w e =
      edgeClass (𝟙 _) (w ≫ S.map (SimplexCategory.σ (0 : Fin 1))) x := fun w =>
    ((congrArg (fun g' => edgeClass g' w e) (Category.comp_id g).symm).trans
      (edgeClass_gammaMap g (𝟙 _) w e).symm).trans
        ((edgeClass_congr (𝟙 _) w h).symm.trans (edgeClass_map _ _ _ x))
  have hd : S.map (SimplexCategory.σ (0 : Fin 1)) ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
      S.map (SimplexCategory.σ (0 : Fin 1)) = S.map (SimplexCategory.σ (0 : Fin 1)) := by
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg S.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))
  let u := v ≫ S.map (SimplexCategory.σ (0 : Fin 1))
  have e₀ : edgeClass g v e = edgeClass g (u ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) e :=
    (same v).trans ((congrArg (fun w => edgeClass (𝟙 _) w x)
      ((congrArg (v ≫ ·) hd.symm).trans (by simp only [u, Category.assoc]))).trans (same _).symm)
  exact e₀.symm ▸ (edgeClass_map g u _ e) ▸ hs g u

section Part

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
include hF hA hι

/-- The part on a closed set of 1-morphisms is Segal in every direction. -/
theorem isSegalSpace_slice_part (m : SegalGamma) (i : Fin 3) (k : Fin 3 → SimplexCategory) :
    IsSegalSpace ((D.obj m).slice i k) := by
  have kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K) := fun m K => (hA.2 m).2.1 K.unop
  have nat : ∀ m {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K'),
      (D.obj m).map f ≫ (ι.app m).app K' = (ι.app m).app K ≫ (A.obj m).map f :=
    fun m _ _ f => (ι.app m).naturality f
  have kD : ∀ l, SSet.KanComplex (((D.obj m).slice i k) _⦋l⦌) := fun l =>
    have := kA m (op ((sliceFunctor i k).obj ⦋l⦌))
    (hι m _).1.kanComplex
  refine ⟨kD, fun p q => ?_⟩
  have hK : ∀ l, SSet.KanComplex (((A.obj m).slice i k) _⦋l⦌) := fun l => kA m _
  have := hK (p + q)
  have := hK p
  have := hK q
  have := hK 0
  refine IsComponentInclusion.isHomotopyPullback (hι m _).1 (hι m _).1 (hι m _).1 (hι m _).1
    (nat m _) (nat m _) (nat m _) (nat m _) (fun z hp hq => ((hι m _).2 z).2 ?_)
    (((hA.2 m).1.1 i k).2 p q)
  have hp' := ((hι m _).2 _).1 hp
  have hq' := ((hι m _).2 _).1 hq
  by_cases hi : i = 0
  · subst hi
    exact hasEdgesIn_of_halves hF z hp' hq'
  · refine hasEdgesIn_of_cover z fun v => ?_
    obtain ⟨t, v', hv⟩ := exists_edge_factor_succ hi k (T := Bool)
      (a := fun t => cond t ⦋p⦌ ⦋q⦌) (fun t => match t with
        | true => SimplexCategory.subinterval (n := p + q) 0 p (by omega)
        | false => SimplexCategory.subinterval (n := p + q) p q le_rfl) (fun x => by
        rcases exists_vertex_halves x with hx | hx
        · exact ⟨true, hx⟩
        · exact ⟨false, hx⟩) v
    cases t
    · exact ⟨_, _, hq', v', hv⟩
    · exact ⟨_, _, hp', v', hv⟩

/-- The part on a closed set of 1-morphisms is complete in every direction. -/
theorem satisfiesCSS_part (m : SegalGamma) (i : Fin 3) : SatisfiesCSS (D.obj m) i := by
  intro k
  refine isCompleteSegalSpace_of_componentInclusion
    (φ := Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op (ι.app m))
    (fun _ => (hι m _).1) ((hA.2 m).2.2 i k) (isSegalSpace_slice_part hF hA hι m i _)
    (fun z hz => ((hι m _).2 z).2 ?_) (fun e he hs ht => ((hι m _).2 e).2 ?_)
  · have face := fun j : Fin 3 => ((hι m _).2 _).1 (hz j)
    refine hasEdgesIn_of_cover z fun v => ?_
    by_cases hi : i = 0
    · subst hi
      let θ : ⦋1⦌ ⟶ ⦋2⦌ := v 0
      obtain ⟨j, θ', hθ⟩ : ∃ (j : Fin 3) (θ' : ⦋1⦌ ⟶ ⦋1⦌),
          θ' ≫ SimplexCategory.δ j = θ := by
        have : ∀ (a b : Fin 3) (hab : a ≤ b), ∃ (j : Fin 3) (c d : Fin 2) (hcd : c ≤ d),
            j.succAbove c = a ∧ j.succAbove d = b := by decide
        obtain ⟨j, c, d, hcd, hc, hd⟩ := this (θ.toOrderHom 0) (θ.toOrderHom 1)
          (θ.toOrderHom.monotone (Fin.zero_le _))
        exact ⟨j, SimplexCategory.mkOfLe c d hcd, SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
            | 0 => hc
            | 1 => hd))⟩
      exact ⟨_, _, face j, exists_edge_factor_zero _ v θ' hθ⟩
    · obtain ⟨j, v', hv⟩ := exists_edge_factor_succ hi _
        (fun j : Fin 3 => SimplexCategory.δ j) (fun x => by
          have vertex : ∀ w : Fin 3, ∃ (j : Fin 3) (c : Fin 2), j.succAbove c = w := by decide
          obtain ⟨j, c, hc⟩ := vertex (x.toOrderHom 0)
          exact ⟨j, SimplexCategory.const ⦋0⦌ ⦋1⦌ c, SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun r => by
              obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
              exact hc))⟩) v
      exact ⟨_, _, face j, v', hv⟩
  · by_cases hi : i = 0
    · subst hi
      exact hasEdgesIn_of_isInvertible hA k he (((hι m _).2 _).1 hs)
    · refine hasEdgesIn_of_cover e fun v => ?_
      obtain ⟨c, v', hv⟩ := exists_edge_factor_succ hi _
        (fun c : Fin 2 => SimplexCategory.const ⦋0⦌ ⦋1⦌ c)
        (fun x => ⟨x.toOrderHom 0, 𝟙 _, (SimplexCategory.eq_const_of_zero x).symm⟩) v
      refine ⟨_, _, ?_, v', hv⟩
      fin_cases c
      · exact ((hι m _).2 _).1 hs
      · exact ((hι m _).2 _).1 ht

/-- The part on a closed set of 1-morphisms is symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_part : IsSymmetricMonoidalComplete D := by
  have kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K) := fun m K => (hA.2 m).2.1 K.unop
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    have := kA m K
    (hι m K).1.kanComplex
  have segal := isSegalSpace_slice_part hF hA hι
  have nat : ∀ m {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K'),
      (D.obj m).map f ≫ (ι.app m).app K' = (ι.app m).app K ≫ (A.obj m).map f :=
    fun m _ _ f => (ι.app m).naturality f
  have sm : IsSymmetricMonoidal D := by
    refine ⟨fun m => ⟨fun i k => segal m i k, fun i k l => ?_⟩, fun m K => ?_⟩
    · have := kA m (op ((freezeFunctor i k).obj (zeroIndex 3)))
      have := kA m (op ((freezeFunctor i k).obj l))
      refine (hι m _).1.isWeakEquivalence (hι m _).1 (f := (A.obj m).map
        ((freezeFunctor i k).map (toZero l)).op) (nat m _) (fun z hz => ((hι m _).2 z).2 ?_)
        ((hA.2 m).1.2 i k l)
      intro g v
      let s : zeroIndex 3 ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
      have e : (freezeFunctor i k).map s ≫ (freezeFunctor i k).map (toZero l) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, show s ≫ toZero l = 𝟙 _ from
          hom_zeroIndex_ext _ _, CategoryTheory.Functor.map_id]
      have h := ((hι m _).2 _).1 hz g (v ≫ (freezeFunctor i k).map s)
      rwa [← Category.comp_id v, ← e, ← Category.assoc, ← edgeClass_map]
    · have := kA (m : ℕ) K
      have : ∀ _ : Fin m, SSet.KanComplex ((A.obj (1 : ℕ)).obj K) := fun _ => kA _ K
      refine IsComponentInclusion.isWeakEquivalence_pi_lift (hι (m : ℕ) K).1
        (fun _ => (hι (1 : ℕ) K).1) (fun β => ?_)
        (fun z hz => ((hι _ K).2 z).2 fun g v => ?_) (hA.1.2 m K)
      · exact congrArg (fun t => t.app K) (ι.naturality (SegalGamma.segalMorphism m β))
      · refine hF.mem_of_segalMorphism v z (fun β => ?_) g
        have h := ((hι _ K).2 _).1 (hz β) (𝟙 _) v
        rwa [edgeClass_gammaMap, Category.comp_id] at h
  exact ⟨sm, fun m => ⟨sm.1 m, fun K => kD m (op K), fun i => satisfiesCSS_part hF hA hι m i⟩⟩

end Part

include hF hA in
/-- **The part on a closed set of 1-morphisms.** The points with all classes of 1-morphisms in
the set form a symmetric monoidal complete 3-fold Segal space. -/
theorem exists_part :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι : D ⟶ A),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z) ∧
      IsSymmetricMonoidalComplete D := by
  obtain ⟨D, ι, hι⟩ := exists_hom_componentInclusion A
    (fun m K => {z | HasEdgesIn F m K z})
    (fun _ _ _ _ h hx g v => edgeClass_congr g v h ▸ hx g v)
    (fun m {K K'} f z hz g v => by
      have := hz g (v ≫ f.unop)
      rwa [← edgeClass_map] at this)
    (fun h K z hz g v => by
      have := hz (h ≫ g) v
      rwa [← edgeClass_gammaMap] at this)
  exact ⟨D, ι, hι, isSymmetricMonoidalComplete_part hF hA hι⟩

end FusionFieldTheory.Dualizable
