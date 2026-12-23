import Canon.HigherCat.GammaComplete
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# The part of a symmetric monoidal n-fold Segal space on a set of objects

A family of sets of vertices of a `Γ`-object in n-uple simplicial spaces that is stable under the
structure maps and consists of whole path components spans a `Γ`-object of component inclusions.
When the vertices are the points all of whose own vertices lie in a set of objects, a point is in
the part as soon as its restrictions to a covering family are, so the part is symmetric monoidal
whenever the whole is.

## Main results

* `CobordismLow.DualLink.exists_hom_lift`: a natural map with vertices in a part factors through
  it.
* `CobordismLow.DualLink.exists_hom_componentInclusion`: the spanned `Γ`-object.
* `CobordismLow.DualLink.mem_range_of_cover`: membership in the part is tested on a cover.
* `CobordismLow.DualLink.exists_symmetricMonoidalPart`: the symmetric monoidal part on a set of
  objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DualLink

variable {n : ℕ}

/-- Component inclusions compose. -/
theorem IsComponentInclusion.comp {A B X : SSet.{u}} {i : A ⟶ B} {j : B ⟶ X}
    (hi : IsComponentInclusion i) (hj : IsComponentInclusion j) :
    IsComponentInclusion (i ≫ j) := by
  refine ⟨fun l a b h => hi.injective l (hj.injective l h), fun s v ⟨a, ha⟩ => ?_⟩
  obtain ⟨b, rfl⟩ := hj.mem_range s v ⟨i.app _ a, ha⟩
  rw [← NatTrans.naturality_apply] at ha
  obtain ⟨c, rfl⟩ := hi.mem_range b v ⟨a, hj.injective _ ha⟩
  exact ⟨c, rfl⟩

/-- A natural map whose vertices lie in a levelwise component inclusion factors through it. -/
theorem exists_hom_lift {B C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {ι : D ⟶ C}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (F : B ⟶ C)
    (hF : ∀ m K b, ((F.app m).app K).app (op ⦋0⦌) b ∈
      Set.range (((ι.app m).app K).app (op ⦋0⦌))) :
    ∃ G : B ⟶ D, G ≫ ι = F := by
  have h : ∀ m K, ∃ k, k ≫ (ι.app m).app K = (F.app m).app K := fun m K =>
    (hι m K).exists_lift _ (hF m K)
  choose k hk using h
  refine ⟨{ app := fun m => { app := k m, naturality := fun K L u => ?_ },
            naturality := fun m m' g => ?_ }, ?_⟩
  · have := (hι m L).mono
    rw [← cancel_mono ((ι.app m).app L), Category.assoc, Category.assoc, hk, (ι.app m).naturality,
      reassoc_of% hk]
    exact (F.app m).naturality u
  · refine NatTrans.ext (funext fun K => ?_)
    have := (hι m' K).mono
    rw [← cancel_mono ((ι.app m').app K)]
    simp only [NatTrans.comp_app, Category.assoc, hk]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, F.naturality, ι.naturality g]
    simp only [NatTrans.comp_app, reassoc_of% hk]
  · exact NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => hk m K))

/-- A family of sets of vertices of the levels of a `Γ`-object in n-uple simplicial spaces that is
stable under the structure maps and consists of whole path components spans a `Γ`-object of
component inclusions. -/
theorem exists_hom_componentInclusion (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (P : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ), Set (((C.obj m).obj K) _⦋0⦌))
    (hP : ∀ m K x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ P m K → y ∈ P m K)
    (hobj : ∀ (m : SegalGamma) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K') x,
      x ∈ P m K → ((C.obj m).map f).app (op ⦋0⦌) x ∈ P m K')
    (hmap : ∀ {m m' : SegalGamma} (g : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) x,
      x ∈ P m K → ((C.map g).app K).app (op ⦋0⦌) x ∈ P m' K) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ι : D ⟶ C),
      ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ x, x ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ x ∈ P m K := by
  let S m K : ((C.obj m).obj K).Subcomplex := InfinityCat.fullSubcomplex _ (P m K)
  have hS : ∀ {m m' : SegalGamma} {K K' : (Fin n → SimplexCategory)ᵒᵖ}
      (φ : (C.obj m).obj K ⟶ (C.obj m').obj K'),
      (∀ x ∈ P m K, φ.app (op ⦋0⦌) x ∈ P m' K') →
        SSet.Subcomplex.range ((S m K).ι ≫ φ) ≤ S m' K' := by
    rintro m m' K K' φ hφ Δ _ ⟨⟨s, hs⟩, rfl⟩ v
    have h := hφ _ (hs v)
    rwa [NatTrans.naturality_apply] at h
  let Y (m : SegalGamma) : NUpleSimplicialSpace.{u} n :=
    { obj := fun K => (S m K : SSet.{u})
      map := fun f => SSet.Subcomplex.lift _ (hS _ (hobj m f))
      map_id := fun K => by
        rw [← cancel_mono (S m K).ι, SSet.Subcomplex.lift_ι, (C.obj m).map_id, Category.comp_id,
          Category.id_comp]
      map_comp := fun f g => by
        rw [← cancel_mono (S m _).ι, SSet.Subcomplex.lift_ι, Category.assoc,
          SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι, (C.obj m).map_comp,
          Category.assoc] }
  let D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
    { obj := Y
      map := fun {m m'} g =>
        { app := fun K => SSet.Subcomplex.lift _ (hS _ (hmap g K))
          naturality := fun K K' f => by
            rw [← cancel_mono (S m' K').ι, Category.assoc, SSet.Subcomplex.lift_ι,
              Category.assoc]
            simp only [Y, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc, Category.assoc,
              (C.map g).naturality] }
      map_id := fun m => NatTrans.ext (funext fun K => by
        rw [← cancel_mono (S m K).ι]
        simp [Y])
      map_comp := fun {m m' m''} g g' => NatTrans.ext (funext fun K => by
        rw [← cancel_mono (S m'' K).ι]
        simp [Y]) }
  let ι : D ⟶ C :=
    { app := fun m =>
        { app := fun K => (S m K).ι
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  refine ⟨D, ι, fun m K =>
    ⟨isComponentInclusion_fullSubcomplex _ (hP m K), fun x => ?_⟩⟩
  have e : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, ((C.obj m).obj K).map v.op x = x := fun v => by
    rw [show v = 𝟙 _ from Subsingleton.elim _ _]
    simp
  refine ⟨?_, fun h => ⟨⟨x, fun v => (e v).symm ▸ h⟩, rfl⟩⟩
  rintro ⟨⟨y, hy⟩, rfl⟩
  exact e (𝟙 _) ▸ hy (𝟙 _)

/-- A vertex of a level of a slice factors through any family covering the vertices of the
simplex. -/
theorem exists_vertex_factor (i : Fin n) (k : Fin n → SimplexCategory) {b : SimplexCategory}
    {T : Type} {a : T → SimplexCategory} (f : ∀ t, a t ⟶ b)
    (hf : ∀ x : ⦋0⦌ ⟶ b, ∃ t w, w ≫ f t = x) (v : zeroIndex n ⟶ (sliceFunctor i k).obj b) :
    ∃ t w, w ≫ (sliceFunctor i k).map (f t) = v := by
  have hi : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 SimplexCategory →
      ∀ x : ⦋0⦌ ⟶ G.obj b, ∃ t w, w ≫ G.map (f t) = x := by
    rintro _ rfl x
    exact hf x
  obtain ⟨t, w, hw⟩ := hi _ (if_pos rfl) (v i)
  have key : ∀ j, ∃ w' : zeroIndex n j ⟶ (sliceFunctor i k).obj (a t) j,
      w' ≫ ((sliceFunctor i k).map (f t)) j = v j := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨w, hw⟩
    · have hc : ∀ G : SimplexCategory ⥤ SimplexCategory,
          G = (Functor.const SimplexCategory).obj (k j) →
          ∀ x : ⦋0⦌ ⟶ G.obj b, ∃ w', w' ≫ G.map (f t) = x := by
        rintro _ rfl x
        exact ⟨x, Category.comp_id x⟩
      exact hc _ (if_neg hj) (v j)
  choose w' hw' using key
  exact ⟨t, w', funext hw'⟩

/-- A point of a slice level is in the part on a set of objects when its restrictions to a family
covering the vertices are. -/
theorem mem_range_of_cover {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {ι : D ⟶ C}
    {Q : ∀ m : SegalGamma, Set (C.obj m).Obj}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        ∀ v : zeroIndex n ⟶ K.unop, ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m)
    (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory) {b : SimplexCategory}
    {T : Type} {a : T → SimplexCategory} (f : ∀ t, a t ⟶ b)
    (z : ((C.obj m).obj (op ((sliceFunctor i k).obj b))) _⦋0⦌)
    (hf : ∀ x : ⦋0⦌ ⟶ b, ∃ t w, w ≫ f t = x)
    (hz : ∀ t, ((C.obj m).map ((sliceFunctor i k).map (f t)).op).app (op ⦋0⦌) z ∈
      Set.range (((ι.app m).app _).app (op ⦋0⦌))) :
    z ∈ Set.range (((ι.app m).app _).app (op ⦋0⦌)) := by
  refine ((hι m _).2 z).2 fun v => ?_
  obtain ⟨t, w, rfl⟩ := exists_vertex_factor i k f hf v
  rw [op_comp, Functor.map_comp]
  exact ((hι m _).2 _).1 (hz t) w

/-- **The symmetric monoidal part on a set of objects.** A set of objects at every value, stable
under the maps of Segal's category, made of whole path components and containing an object whose
components it contains, spans a symmetric monoidal n-fold Segal space: the points all of whose
vertices are in the set. -/
theorem exists_symmetricMonoidalPart {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidal C) (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (Q : ∀ m : SegalGamma, Set (C.obj m).Obj)
    (hQ : ∀ m x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ Q m → y ∈ Q m)
    (hmap : ∀ {m m' : SegalGamma} (g : m ⟶ m') t,
      t ∈ Q m → ((C.map g).app (op (zeroIndex n))).app (op ⦋0⦌) t ∈ Q m')
    (hsegal : ∀ (m : ℕ) t,
      (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app (op (zeroIndex n))).app (op ⦋0⦌) t ∈
        Q (1 : ℕ)) → t ∈ Q m) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          ∀ v : zeroIndex n ⟶ K.unop, ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m) ∧
      IsSymmetricMonoidal D := by
  obtain ⟨D, ι, hι⟩ := exists_hom_componentInclusion C
    (fun m K => {z | ∀ v : zeroIndex n ⟶ K.unop, ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m})
    (fun m K x y h hx v => hQ m _ _ ((SSet.mapπ₀_mk _ x).symm.trans
      ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ y))) (hx v))
    (fun m {K K'} f z hz v => by
      have h := hz (v ≫ f.unop)
      rwa [op_comp, Functor.map_comp, Quiver.Hom.op_unop] at h)
    (fun {m m'} g K z hz v => by
      have e : ((C.obj m').map v.op).app (op ⦋0⦌) (((C.map g).app K).app (op ⦋0⦌) z) =
          ((C.map g).app (op (zeroIndex n))).app (op ⦋0⦌)
            (((C.obj m).map v.op).app (op ⦋0⦌) z) :=
        (congrArg (fun t => t.app (op ⦋0⦌) z) ((C.map g).naturality v.op)).symm
      rw [e]
      exact hmap g _ (hz v))
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    have := kC m K
    (hι m K).1.kanComplex
  have segal : ∀ (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory),
      IsSegalSpace ((D.obj m).slice i k) := fun m i k => by
    refine ⟨fun l => kD m _, fun p q => ?_⟩
    have hK : ∀ l, SSet.KanComplex (((C.obj m).slice i k) _⦋l⦌) := fun l => kC m _
    have := hK (p + q)
    have := hK p
    have := hK q
    have := hK 0
    refine IsComponentInclusion.isHomotopyPullback (hι m _).1 (hι m _).1 (hι m _).1 (hι m _).1
      ((ι.app m).naturality _) ((ι.app m).naturality _) ((ι.app m).naturality _)
      ((ι.app m).naturality _) (fun z hp hq => ?_) (((hC.1 m).1 i k).2 p q)
    refine mem_range_of_cover hι m i k (T := Bool) (a := fun t => cond t ⦋p⦌ ⦋q⦌) (fun t =>
      match t with
      | true => SimplexCategory.subinterval (n := p + q) 0 p (by omega)
      | false => SimplexCategory.subinterval (n := p + q) p q le_rfl) z (fun x => ?_)
      (fun t => match t with
        | true => hp
        | false => hq)
    let r : Fin (p + q + 1) := x.toOrderHom 0
    rcases le_or_gt r.val p with hr | hr
    · exact ⟨true, SimplexCategory.const ⦋0⦌ ⦋p⦌ ⟨r.val, Nat.lt_succ_of_le hr⟩,
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by
          obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
          exact Fin.ext (Nat.add_zero _)))⟩
    · exact ⟨false, SimplexCategory.const ⦋0⦌ ⦋q⦌ ⟨r.val - p, by
          have := r.isLt
          show _ < q + 1
          omega⟩,
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by
          obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
          exact Fin.ext (Nat.sub_add_cancel hr.le)))⟩
  refine ⟨D, ι, hι, ?_⟩
  refine ⟨fun m => ⟨fun i k => segal m i k, fun i k l => ?_⟩, fun m K => ?_⟩
  · have := kC m (op ((freezeFunctor i k).obj (zeroIndex n)))
    have := kC m (op ((freezeFunctor i k).obj l))
    refine (hι m _).1.isWeakEquivalence (hι m _).1 (f := (C.obj m).map
      ((freezeFunctor i k).map (toZero l)).op) ((ι.app m).naturality _)
      (fun z hz => ((hι m _).2 z).2 fun v => ?_) ((hC.1 m).2 i k l)
    let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
    have e : (freezeFunctor i k).map s ≫ (freezeFunctor i k).map (toZero l) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, show s ≫ toZero l = 𝟙 _ from
        hom_zeroIndex_ext _ _, CategoryTheory.Functor.map_id]
    have h := ((hι m _).2 _).1 hz (v ≫ (freezeFunctor i k).map s)
    rwa [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, Category.assoc, e,
      Category.comp_id] at h
  · have := kC (m : ℕ) K
    have : ∀ _ : Fin m, SSet.KanComplex ((C.obj (1 : ℕ)).obj K) := fun _ => kC _ K
    refine IsComponentInclusion.isWeakEquivalence_pi_lift (hι (m : ℕ) K).1
      (fun _ => (hι (1 : ℕ) K).1) (fun β => ?_)
      (fun z hz => ((hι _ K).2 z).2 fun v => hsegal m _ fun β => ?_) (hC.2 m K)
    · exact congrArg (fun t => t.app K) (ι.naturality (SegalGamma.segalMorphism m β))
    · have h := ((hι _ K).2 _).1 (hz β) v
      have e := congrArg (fun t => t.app (op ⦋0⦌) z)
        ((C.map (SegalGamma.segalMorphism m β)).naturality v.op)
      exact Eq.mpr (congrArg (· ∈ Q (1 : ℕ)) e) h

end CobordismLow.DualLink
