import Canon.Lemmas.CategoryTheory.Triangulated.FreeResolutionMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.PushTensor
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteTotalisationVanishing
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistColimit
import Canon.Lemmas.DerivedGeometry.SupportConditions.SectionCompact
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisationOfResolutionSource

/-!
# Detection by twists of the source

Let `z k` be a filtered family of objects of a category of sections over the simplices, covariant
in maps out of them: in the application the twists of a coherent sheaf `x` by the duals of the
coherent subsheaves of the functions pushed forward from an atlas.  If the maps out of the values
of each `z k` into those of `F` are cartesian modules and their colimit over `k` is a cartesian
module tensored with the functions pushed forward from a set with a point, then the value of this
module at the set, the maps `x ⟶ F` there, is zero as soon as nothing maps from the `z k` to `F`.
Only twists of the source enter, so no action of perfect sheaves on the receiving sections is
needed.

## Main results

* `DerivedGeometry.SupportConditions.subsingleton_value_of_twists`
* `DerivedGeometry.SupportConditions.subsingleton_value_point_of_twists`: the twists are by the
  members of a system of submodules of the functions pushed forward from the point.
-/

universe v' v w u₀ u' u uU

noncomputable section

open CategoryTheory Limits Pretriangulated Opposite Simplicial

namespace DerivedGeometry.SupportConditions

open TotalisationTower NerveModule

/-- A levelwise identification compatible with transport carries the differential of cochains to
the coboundary. -/
theorem apply_cochains_d_eq_coboundary {S : Type u} [Category.{v} S] [Preadditive S]
    {E : ℕ → Type u'} [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)] {G : ∀ n, S ⥤ E n}
    {x : S} (A : SimplexTransport G x) {M : S} {W : FintypeCat.{0} ⥤ AddCommGrpCat.{uU}}
    (e : ∀ n : ℕ, W.obj (FintypeCat.ofSimplex.obj ⦋n⦌) →+ ((G n).obj x ⟶ (G n).obj M))
    (he : ∀ (n : ℕ) (i : Fin (n + 2)) z,
      e (n + 1) (W.map (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) z) =
        A.act (SimplexCategory.δ i) M (e n z))
    (n : ℕ) (z : (FintypeCat.cochains.obj W).X n) :
    e (n + 1) ((FintypeCat.cochains.obj W).d n (n + 1) z) = A.coboundary M n (e n z) := by
  rw [FintypeCat.cochains_obj_d, A.coboundary_apply]
  let ev : (W.obj (FintypeCat.ofSimplex.obj ⦋n⦌) ⟶ W.obj (FintypeCat.ofSimplex.obj ⦋n + 1⦌)) →+
      ((G (n + 1)).obj x ⟶ (G (n + 1)).obj M) :=
    AddMonoidHom.mk' (fun f => e (n + 1) (f.hom z)) fun f g => map_add _ _ _
  refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (map_zsmul ev _ _).trans (congrArg _ (he n i z))

/-- The same, for a map to the cochains. -/
theorem cochains_d_apply_eq {S : Type u} [Category.{v} S] [Preadditive S]
    {E : ℕ → Type u'} [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)] {G : ∀ n, S ⥤ E n}
    {x : S} (A : SimplexTransport G x) {M : S} {W : FintypeCat.{0} ⥤ AddCommGrpCat.{uU}}
    (β : ∀ n : ℕ, ((G n).obj x ⟶ (G n).obj M) →+ W.obj (FintypeCat.ofSimplex.obj ⦋n⦌))
    (hβ : ∀ (n : ℕ) (i : Fin (n + 2)) a, β (n + 1) (A.act (SimplexCategory.δ i) M a) =
      W.map (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) (β n a))
    (n : ℕ) (a : (G n).obj x ⟶ (G n).obj M) :
    β (n + 1) (A.coboundary M n a) = (FintypeCat.cochains.obj W).d n (n + 1) (β n a) := by
  rw [FintypeCat.cochains_obj_d, A.coboundary_apply, map_sum]
  let ev : (W.obj (FintypeCat.ofSimplex.obj ⦋n⦌) ⟶ W.obj (FintypeCat.ofSimplex.obj ⦋n + 1⦌)) →+
      W.obj (FintypeCat.ofSimplex.obj ⦋n + 1⦌) :=
    AddMonoidHom.mk' (fun f => f.hom (β n a)) fun f g => rfl
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum ev _ _).symm
  rw [map_zsmul]
  exact (congrArg _ (hβ n i a)).trans (map_zsmul ev _ _).symm

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S] [IsTriangulated S]
  [HasColimitsOfShape (Discrete ℕ) S]
  {E : ℕ → Type u'} [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)]
  [∀ n, HasZeroObject (E n)] [∀ n, HasShift (E n) ℤ]
  [∀ n (m : ℤ), (shiftFunctor (E n) m).Additive] [∀ n, Pretriangulated (E n)]
  {G : ∀ n, S ⥤ E n} [∀ n, (G n).CommShift ℤ] [∀ n, (G n).IsTriangulated]
  [∀ n, PreservesColimitsOfShape (Discrete ℕ) (G n)]

/-- **Detection by twists.** If nothing maps from a filtered family of objects to a translate of
`F` and the maps out of their values form cartesian modules with colimit a cartesian module
tensored with the functions pushed forward from a set with a point, the value of the latter
module at the set is zero. -/
theorem subsingleton_value_of_twists
    (hG : ∀ {A B : S} (f : A ⟶ B), (∀ n, IsIso ((G n).map f)) → IsIso f)
    {K : Type u₀} [Category.{w} K] [IsFiltered K] (z : Kᵒᵖ ⥤ S) (F : S)
    (A : ∀ k, SimplexTransport G (z.obj (op k)))
    (hA : ∀ {k l : K} (f : k ⟶ l) (n : ℕ) (i : Fin (n + 2)) (M : S)
      (b : (G n).obj (z.obj (op k)) ⟶ (G n).obj M),
      (A l).act (SimplexCategory.δ i) M ((G n).map (z.map f.op) ≫ b) =
        (G (n + 1)).map (z.map f.op) ≫ (A k).act (SimplexCategory.δ i) M b)
    {L : K → ℕ → S} {η : ∀ k n, (G n).obj (z.obj (op k)) ⟶ (G n).obj (L k n)}
    (hL : ∀ k, (A k).IsFree (L k) (η k))
    {U : FintypeCat.{0} ⥤ CommRingCat.{uU}} {d₀ : ℕ} (hU : IsAdmissible U d₀)
    (hfin : ∀ k (j : ℤ), ∃ M : NerveModule U, IsCartesian M ∧
      ∃ e : ∀ n : ℕ, ((underlying U).obj M).obj (FintypeCat.ofSimplex.obj ⦋n⦌) ≃+
          ((G n).obj (z.obj (op k)) ⟶ (G n).obj (F⟦j⟧)),
        ∀ (n : ℕ) (i : Fin (n + 2)) a,
          e (n + 1) (((underlying U).obj M).map
              (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) a) =
            (A k).act (SimplexCategory.δ i) (F⟦j⟧) (e n a))
    {M : ℤ → NerveModule U} (hM : ∀ j, IsCartesian (M j)) {T : FintypeCat.{0}} (t : T)
    (β : ∀ k (j : ℤ) (n : ℕ), ((G n).obj (z.obj (op k)) ⟶ (G n).obj (F⟦j⟧)) →+
      (pushTensor (M j) T).obj (FintypeCat.ofSimplex.obj ⦋n⦌))
    (hβθ : ∀ k j (n : ℕ) (i : Fin (n + 2)) a,
      β k j (n + 1) ((A k).act (SimplexCategory.δ i) (F⟦j⟧) a) =
        (pushTensor (M j) T).map (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) (β k j n a))
    (hβk : ∀ {k l : K} (f : k ⟶ l) j n a, β l j n ((G n).map (z.map f.op) ≫ a) = β k j n a)
    (hsurj : ∀ j n y, ∃ k a, β k j n a = y)
    (hdie : ∀ k j n a, β k j n a = 0 →
      ∃ (l : K) (f : k ⟶ l), (G n).map (z.map f.op) ≫ a = 0)
    (i : ℤ) (hzero : ∀ k (g : z.obj (op k) ⟶ F⟦i⟧), g = 0) :
    Subsingleton (((underlying U).obj (M i)).obj T) := by
  obtain ⟨N, hN⟩ := hU.exists_bound
  -- maps out of free objects are maps out of values
  let ev : ∀ k n (j : ℤ), (L k n ⟶ F⟦j⟧) ≃+ ((G n).obj (z.obj (op k)) ⟶ (G n).obj (F⟦j⟧)) :=
    fun k n j => AddEquiv.ofBijective (AddMonoidHom.mk' (fun f => η k n ≫ (G n).map f)
      fun f g => by rw [Functor.map_add, Preadditive.comp_add]) ((hL k).bijective n _)
  have hev : ∀ k n j f, ev k (n + 1) j ((hL k).d n ≫ f) =
      (A k).coboundary (F⟦j⟧) n (ev k n j f) := fun k n j f => (hL k).comp_map_d_comp n f
  have R : ∀ k, ResolutionTower G (L k) (z.obj (op k)) (hL k).d (hL k).e := fun k =>
    (hL k).isLevelwiseResolution.nonempty_resolutionTower.some
  let X : K → TotalisationTower := fun k => ofResolution (R k) F
  have hr : ∀ k, (X k).r N i = 0 := fun k => by
    refine IsExactAbove.r_eq_zero_of_limit ?_ (ofResolutionLimit (R k) F hG) (hzero k)
    refine isExactAbove_ofResolution (R k) (hL k).d_comp_d fun s j hs => ?_
    obtain ⟨M', hM', e, he⟩ := hfin k j
    refine exists_comp_of_cochains (fun n => (e n).trans (ev k n j).symm) (fun n a => ?_)
      (hN M' hM') hs
    refine (ev k (n + 1) j).injective (Eq.trans ?_ (hev k n j _).symm)
    exact ((ev k (n + 1) j).apply_symm_apply _).trans
      ((apply_cochains_d_eq_coboundary (A k) (fun n => (e n).toAddMonoidHom) he n a).trans
        (congrArg _ ((ev k n j).apply_symm_apply _).symm))
  -- the maps of free objects and of towers
  choose φ hφ using fun {k l : K} (f : k ⟶ l) n =>
    ((hL l).existsUnique_map (η' := η k) (L' := L k) (z.map f.op) n).exists
  have hevφ : ∀ {k l : K} (f : k ⟶ l) n j g,
      ev l n j (φ f n ≫ g) = (G n).map (z.map f.op) ≫ ev k n j g := fun f n j g => by
    change η _ n ≫ (G n).map _ = _ ≫ η _ n ≫ _
    rw [Functor.map_comp, reassoc_of% hφ f n]
  have hΦ : ∀ {k l : K} (f : k ⟶ l), ∃ Φ : TotalisationTower.Hom (X k) (X l),
      ∀ (s : ℕ) (i j : ℤ) (h : j + (s : ℤ) = i) g,
        Φ.onC s i (termCochain (R k) s i j h g) = termCochain (R l) s i j h (φ f s ≫ g) :=
    fun {k l} f => exists_hom_ofResolution (R l) (R k) F (hL l).isLevelwiseResolution.eq_zero
      (fun n m B C g hg b => (hL l).exists_lift m g hg b) (z.map f.op) (φ f)
      ((hL l).d_comp (hL k) (hA f) (hφ f)) ((hL l).e_comp (hL k) (hφ f))
  choose Φ hΦ using @hΦ
  -- cochains in the colimit
  have hd : ∀ k j n a, β k j (n + 1) ((A k).coboundary (F⟦j⟧) n a) =
      (FintypeCat.cochains.obj (pushTensor (M j) T)).d n (n + 1) (β k j n a) := fun k j n a =>
    cochains_d_apply_eq (A k) (β k j) (hβθ k j) n a
  have hnat : ∀ {k l : K} (f : k ⟶ l) (j : ℤ) n a,
      (A l).coboundary (F⟦j⟧) n ((G n).map (z.map f.op) ≫ a) =
        (G (n + 1)).map (z.map f.op) ≫ (A k).coboundary (F⟦j⟧) n a := fun f j n a => by
    simp only [SimplexTransport.coboundary_apply, hA, Preadditive.comp_sum,
      Preadditive.comp_zsmul]
  have hcomp : ∀ {k l m : K} (f : k ⟶ l) (g : l ⟶ m) (n : ℕ) (j : ℤ)
      (a : (G n).obj (z.obj (op k)) ⟶ (G n).obj (F⟦j⟧)),
      (G n).map (z.map (f ≫ g).op) ≫ a =
        (G n).map (z.map g.op) ≫ (G n).map (z.map f.op) ≫ a := fun f g n j a => by
    rw [op_comp, z.map_comp, Functor.map_comp, Category.assoc]
  have hex : ∀ k s (c : (X k).C (s + 1) (i + 1)), (X k).d (s + 1) (i + 1) c = 0 →
      ∃ (l : K) (f : k ⟶ l) (c' : (X l).C s i),
        (Φ f).onC (s + 1) (i + 1) c = (X l).d s i c' := by
    intro k s c hc
    obtain ⟨g, rfl⟩ := (bijective_termCochain (R k) (s + 1) (i + 1) (i - s) (by omega)).2 c
    rw [d_termCochain, neg_eq_zero] at hc
    have hg : (hL k).d (s + 1) ≫ g = 0 :=
      (bijective_termCochain (R k) _ _ (i - s) (by omega)).1 (hc.trans (map_zero _).symm)
    let C := FintypeCat.cochains.obj (pushTensor (M (i - s)) T)
    have hb : C.d (s + 1) (s + 2) (β k _ (s + 1) (ev k (s + 1) _ g)) = 0 :=
      (hd k _ (s + 1) _).symm.trans (by rw [← hev, hg, map_zero, map_zero]; rfl)
    have hC : (C.sc' s (s + 1) (s + 2)).Exact :=
      (C.exactAt_iff' s (s + 1) (s + 2) (by simp) (by simp)).1
        ((C.exactAt_iff_isZero_homology _).2
          ((hM _).isZero_homology_cochains_pushTensor t (Nat.succ_pos s)))
    obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).1 hC _ hb
    obtain ⟨l₀, a, rfl⟩ := hsurj _ s w
    let l := IsFiltered.max k l₀
    let f := IsFiltered.leftToMax k l₀
    let f₀ := IsFiltered.rightToMax k l₀
    obtain ⟨m, h, hh⟩ := hdie l _ (s + 1)
      ((G (s + 1)).map (z.map f.op) ≫ ev k (s + 1) _ g -
        (A l).coboundary _ s ((G s).map (z.map f₀.op) ≫ a)) (by
          rw [map_sub, hβk, hd, hβk]
          exact sub_eq_zero.2 hw.symm)
    rw [Preadditive.comp_sub, sub_eq_zero, ← hcomp, ← hnat, ← hcomp] at hh
    obtain ⟨g', hg'⟩ := (ev m s (i - s)).surjective ((G s).map (z.map (f₀ ≫ h).op) ≫ a)
    refine ⟨m, f ≫ h, -termCochain (R m) s i (i - s) (by omega) g', ?_⟩
    rw [map_neg, d_termCochain, neg_neg, hΦ]
    refine congrArg _ ((ev m (s + 1) (i - s)).injective ?_)
    rw [hevφ, hev, hg', hh]
  have hid : ∀ k c, (Φ (𝟙 k)).onC 0 i c = c := fun k c => by
    obtain ⟨g, rfl⟩ := (bijective_termCochain (R k) 0 i i (by simp)).2 c
    rw [hΦ]
    refine congrArg _ ((ev k 0 i).injective ?_)
    rw [hevφ, op_id, z.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hcomp₀ : ∀ {k l m : K} (f : k ⟶ l) (g : l ⟶ m) c,
      (Φ (f ≫ g)).onC 0 i c = (Φ g).onC 0 i ((Φ f).onC 0 i c) := fun {k l m} f g c => by
    obtain ⟨h, rfl⟩ := (bijective_termCochain (R k) 0 i i (by simp)).2 c
    rw [hΦ, hΦ, hΦ]
    refine congrArg _ ((ev m 0 i).injective ?_)
    rw [hevφ, hevφ, hevφ, hcomp]
  -- cocycles of degree zero in the colimit vanish
  let C := FintypeCat.cochains.obj (pushTensor (M i) T)
  have h₀ : IsZero (C.homology 0) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      C.exactAt_iff' 0 0 1 (CochainComplex.prev_nat_zero) (CochainComplex.next ℕ 0),
      ShortComplex.ab_exact_iff]
    intro b hb
    refine ⟨0, (map_zero _).trans (Eq.symm ?_)⟩
    obtain ⟨k, a, rfl⟩ := hsurj i 0 b
    obtain ⟨l, f, hl⟩ := hdie k i 1 _ ((hd k i 0 a).trans hb)
    rw [← hnat] at hl
    obtain ⟨g, hg⟩ := (ev l 0 i).surjective ((G 0).map (z.map f.op) ≫ a)
    have hy : (X l).d 0 i (termCochain (R l) 0 i i (by simp) g) = 0 := by
      rw [d_termCochain, neg_eq_zero]
      refine (congrArg _ ((ev l 1 i).injective ?_)).trans (map_zero _)
      rw [hev, hg, hl, map_zero]
    obtain ⟨m, h, hm⟩ := exists_onC_eq_zero X Φ i hid hcomp₀ hr hex hy
    rw [hΦ] at hm
    have hm' := (bijective_termCochain (R m) 0 i i (by simp)).1 (hm.trans (map_zero _).symm)
    have hz := (hevφ h 0 i g).symm.trans ((congrArg (ev m 0 i) hm').trans (map_zero _))
    rw [hg, ← hcomp] at hz
    rw [← hβk (f ≫ h) i 0 a, hz, map_zero]
    rfl
  exact AddCommGrpCat.subsingleton_of_isZero
    (h₀.of_iso ((hM i).homologyZeroPushTensorIso t))

open FintypeCat in
/-- **Detection by twists from a system of submodules.** Let `V` exhaust the functions pushed
forward from the point and let `α` send `M ⊗ V a` to the maps out of the values of the twist by
the dual of `V a`, with values and kernels attained at later stages. If nothing maps from the
twists to a translate of `F`, the value of `M` at the point is zero. -/
theorem subsingleton_value_point_of_twists
    (hG : ∀ {A B : S} (f : A ⟶ B), (∀ n, IsIso ((G n).map f)) → IsIso f)
    {ι : Type uU} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (z : ιᵒᵖ ⥤ S) (F : S)
    (A : ∀ a, SimplexTransport G (z.obj (op a)))
    (hA : ∀ {a b : ι} (h : a ≤ b) (n : ℕ) (i : Fin (n + 2)) (M : S)
      (f : (G n).obj (z.obj (op a)) ⟶ (G n).obj M),
      (A b).act (SimplexCategory.δ i) M ((G n).map (z.map (homOfLE h).op) ≫ f) =
        (G (n + 1)).map (z.map (homOfLE h).op) ≫ (A a).act (SimplexCategory.δ i) M f)
    {L : ι → ℕ → S} {η : ∀ a n, (G n).obj (z.obj (op a)) ⟶ (G n).obj (L a n)}
    (hL : ∀ a, (A a).IsFree (L a) (η a))
    {U : FintypeCat.{0} ⥤ CommRingCat.{uU}} {d₀ : ℕ} (hU : IsAdmissible U d₀)
    (hfin : ∀ a (j : ℤ), ∃ M : NerveModule U, IsCartesian M ∧
      ∃ e : ∀ n : ℕ, ((underlying U).obj M).obj (ofSimplex.obj ⦋n⦌) ≃+
          ((G n).obj (z.obj (op a)) ⟶ (G n).obj (F⟦j⟧)),
        ∀ (n : ℕ) (i : Fin (n + 2)) x,
          e (n + 1) (((underlying U).obj M).map (ofSimplex.map (SimplexCategory.δ i)) x) =
            (A a).act (SimplexCategory.δ i) (F⟦j⟧) (e n x))
    (V : ι ⥤ NerveModule U)
    (p : ∀ a (R : FintypeCat.{0}), (eval U R).obj (V.obj a) →+ U.obj ((appendRight point).obj R))
    (hp : ∀ a R (r : U.obj R) x, p a R (r • x) = U.map (inlHom R point) r * p a R x)
    (hpθ : ∀ a {R R' : FintypeCat.{0}} (f : R ⟶ R') x,
      p a R' (transition (V.obj a) f x) = U.map ((appendRight point).map f) (p a R x))
    (hpt : ∀ {a b} (h : a ≤ b) R x, p b R ((eval U R).map (V.map (homOfLE h)) x) = p a R x)
    (hinj : ∀ a R, Function.Injective (p a R))
    (hunion : ∀ (R : FintypeCat.{0}), R → ∀ c, ∃ a x, p a R x = c)
    {M : ℤ → NerveModule U} (hM : ∀ j, IsCartesian (M j))
    (α : ∀ a (j : ℤ) n, TensorProduct (U.obj (ofSimplex.obj ⦋n⦌))
      ((eval U (ofSimplex.obj ⦋n⦌)).obj (M j)) ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a)) →+
        ((G n).obj (z.obj (op a)) ⟶ (G n).obj (F⟦j⟧)))
    (hαT : ∀ {a b} (h : a ≤ b) j n x, (G n).map (z.map (homOfLE h).op) ≫ α a j n x =
      α b j n (((eval U _).map (V.map (homOfLE h))).hom.lTensor _ x))
    (hαθ : ∀ a j n (i : Fin (n + 2)) x v,
      (A a).act (SimplexCategory.δ i) (F⟦j⟧) (α a j n (x ⊗ₜ v)) =
        α a j (n + 1) (NerveModule.transition (M j) (ofSimplex.map (SimplexCategory.δ i)) x ⊗ₜ
          NerveModule.transition (V.obj a) (ofSimplex.map (SimplexCategory.δ i)) v))
    (hlater : ∀ a j n, ∃ b, ∃ h : a ≤ b,
      (∀ f, ∃ x, (G n).map (z.map (homOfLE h).op) ≫ f = α b j n x) ∧
      ∀ x, α a j n x = 0 → ((eval U _).map (V.map (homOfLE h))).hom.lTensor _ x = 0)
    (i : ℤ) (hzero : ∀ a (g : z.obj (op a) ⟶ F⟦i⟧), g = 0) :
    Subsingleton (((underlying U).obj (M i)).obj point) := by
  have hβ := fun j => exists_twist_colimit V p hp hpθ hpt hinj hunion (M j)
    (W := fun a n => (G n).obj (z.obj (op a)) ⟶ (G n).obj (F⟦j⟧))
    (fun h n => Preadditive.leftComp _ ((G n).map (z.map (homOfLE h).op)))
    (fun {a b c} h h' n f => ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f)
      (by rw [← Functor.map_comp, ← z.map_comp, ← op_comp, homOfLE_comp]))))
    (fun a n i => (A a).act (SimplexCategory.δ i) (F⟦j⟧))
    (fun h n i f => (hA h n i _ f).symm)
    (fun a n => α a j n) (fun h n x => hαT h j n x) (fun a n i x v => hαθ a j n i x v)
    (fun a n => hlater a j n)
  choose β hβθ hβT hsurj hdie using hβ
  refine subsingleton_value_of_twists hG z F A (fun f => hA (leOfHom f)) hL hU hfin hM
    PUnit.unit (fun a j n => β j a n) (fun a j => hβθ j a)
    (fun f j n x => hβT j (leOfHom f) n x) hsurj (fun a j n x hx => ?_) i hzero
  obtain ⟨b, h, hb⟩ := hdie j a n x hx
  exact ⟨b, homOfLE h, hb⟩

end DerivedGeometry.SupportConditions

end
