import Canon.Lemmas.Algebra.Homology.DerivedCategory.StabilisingTower
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-!
# Cones over the homotopy limit of a tower

An additive functor to abelian groups that preserves countable products is applied to a tower of
complexes. Where the cones of the transitions from `N` on become exact, the cone of the projection
from the homotopy limit to the member `N` becomes so.

## Main results

* `CochainComplex.exactAt_map_mappingCone_iff`: exactness of the image of a cone, on elements.
* `CochainComplex.exactAt_map_mappingCone_tower`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex CochainComplex.HomComplex

universe w v u

/-- A sequence with given entry at `N` in which neighbours are related, if the relation can be
continued upwards from `N` and downwards below it. -/
theorem exists_sequence_of_rel {α : ℕ → Type w} [∀ l, Nonempty (α l)] {P : ∀ l, α l → Prop}
    {R : ∀ l, α l → α (l + 1) → Prop} {N : ℕ} {a : α N} (ha : P N a)
    (up : ∀ l, N ≤ l → ∀ x, P l x → ∃ y, P (l + 1) y ∧ R l x y)
    (down : ∀ l, l < N → ∀ y, P (l + 1) y → ∃ x, P l x ∧ R l x y) :
    ∃ f : ∀ l, α l, f N = a ∧ (∀ l, P l (f l)) ∧ ∀ l, R l (f l) (f (l + 1)) := by
  have key (M : ℕ) (hM : M ≤ N) (g : ∀ l, α l) (hg : g N = a)
      (h : ∀ l, M ≤ l → P l (g l) ∧ R l (g l) (g (l + 1))) :
      ∃ f : ∀ l, α l, f N = a ∧ (∀ l, P l (f l)) ∧ ∀ l, R l (f l) (f (l + 1)) := by
    induction M generalizing g with
    | zero => exact ⟨g, hg, fun l => (h l l.zero_le).1, fun l => (h l l.zero_le).2⟩
    | succ M ih =>
      obtain ⟨x, hx, hx'⟩ := down M hM (g (M + 1)) (h _ le_rfl).1
      refine ih (by omega) (Function.update g M x) ?_ fun l hl => ?_
      · rwa [Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne (show l + 1 ≠ M by omega)]
        rcases hl.eq_or_lt with rfl | hl
        · rw [Function.update_self]
          exact ⟨hx, hx'⟩
        · rw [Function.update_of_ne (by omega)]
          exact h l hl
  classical
  choose! s hs hs' using up
  let g : ∀ l, α l := fun l => Nat.rec (motive := α)
    (if h : N = 0 then cast (congrArg α h) a else Classical.arbitrary _)
    (fun l x => if h : N = l + 1 then cast (congrArg α h) a else s l x) l
  have hgN : g N = a := by
    cases N with
    | zero => simp [g]
    | succ N => simp [g]
  have hg (l : ℕ) (hl : N ≤ l) : g (l + 1) = s l (g l) := by
    simp only [g]
    rw [dif_neg (by omega)]
  have hP (l : ℕ) (hl : N ≤ l) : P l (g l) := by
    induction l, hl using Nat.le_induction with
    | base => rwa [hgN]
    | succ l hl ih =>
      rw [hg l hl]
      exact hs l hl _ ih
  exact key N le_rfl g hgN fun l hl => ⟨hP l hl, hg l hl ▸ hs' l hl _ (hP l hl)⟩

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

section Cone

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The cone is exact in a degree if the map is onto on cohomology there and injective in the
next. -/
theorem exactAt_mappingCone (n m : ℤ) (h : n + 1 = m) [Epi (homologyMap φ n)]
    [Mono (homologyMap φ m)] : (mappingCone φ).ExactAt n := by
  let := HasDerivedCategory.standard C
  let T := mappingCone.triangle φ
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  have h₁ : homologyMap T.mor₂ n = 0 := (cancel_epi (homologyMap φ n)).1
    ((homologyMap_comp_eq_zero_of_distTriang T hT n).trans comp_zero.symm)
  have h₂ : homologyδOfTriangle T n m h = 0 := (cancel_mono (homologyMap φ m)).1
    ((homologyδOfTriangle_homologyMap T hT n m h).trans zero_comp.symm)
  rw [exactAt_iff_isZero_homology]
  exact (homologyMap_exact₃_of_distTriang T hT n m h).isZero_X₂ h₁ h₂

/-- A map is onto on cohomology in the degrees where its cone is exact. -/
theorem epi_homologyMap_of_exactAt (n : ℤ) (h : (mappingCone φ).ExactAt n) :
    Epi (homologyMap φ n) := by
  let := HasDerivedCategory.standard C
  exact (homologyMap_exact₂_of_distTriang (mappingCone.triangle φ)
    (DerivedCategory.mappingCone_triangle_distinguished φ) n).epi_f
      (h.isZero_homology.eq_of_tgt _ _)

/-- A map is injective on cohomology in the degrees after those where its cone is exact. -/
theorem mono_homologyMap_of_exactAt (n m : ℤ) (h : n + 1 = m) (hn : (mappingCone φ).ExactAt n) :
    Mono (homologyMap φ m) := by
  let := HasDerivedCategory.standard C
  exact (homologyMap_exact₁_of_distTriang (mappingCone.triangle φ)
    (DerivedCategory.mappingCone_triangle_distinguished φ) n m h).mono_g
      (hn.isZero_homology.eq_of_src _ _)

variable (F : C ⥤ AddCommGrpCat.{w}) [F.Additive]

/-- Exactness of the cone of a map, on elements. -/
theorem exactAt_map_mappingCone_iff (p n q r : ℤ) (hp : p + 1 = n) (hq : n + 1 = q)
    (hr : q + 1 = r) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone φ)).ExactAt n ↔
      ∀ (s : F.obj (K.X q)) (y : F.obj (L.X n)), F.map (K.d q r) s = 0 →
        F.map (L.d n q) y = F.map (φ.f q) s → ∃ (s' : F.obj (K.X n)) (z : F.obj (L.X p)),
          F.map (K.d n q) s' = s ∧ F.map (φ.f n) s' = y + F.map (L.d p n) z := by
  let M := mappingCone φ
  have add {A B : C} (f g : A ⟶ B) (x : F.obj A) : F.map (f + g) x = F.map f x + F.map g x := by
    rw [F.map_add]; rfl
  have sub {A B : C} (f g : A ⟶ B) (x : F.obj A) : F.map (f - g) x = F.map f x - F.map g x := by
    rw [F.map_sub]; rfl
  have neg {A B : C} (f : A ⟶ B) (x : F.obj A) : F.map (-f) x = -F.map f x := by
    rw [F.map_neg]; rfl
  have zer {A B : C} (x : F.obj A) : F.map (0 : A ⟶ B) x = 0 := by
    rw [F.map_zero]; rfl
  have one {A : C} (x : F.obj A) : F.map (𝟙 A) x = x := by
    rw [F.map_id]; rfl
  have comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
      F.map (f ≫ g) x = F.map g (F.map f x) := by rw [F.map_comp]; rfl
  let inl (i j : ℤ) (h : i + -1 = j) := (mappingCone.inl φ).v i j h
  let fst (i j : ℤ) (h : i + 1 = j) := (mappingCone.fst φ).1.v i j h
  let snd (i : ℤ) := (mappingCone.snd φ).v i i (add_zero i)
  let inr (i : ℤ) := (mappingCone.inr φ).f i
  have hinl (i j k : ℤ) (hij : i + -1 = j) (hik : k + -1 = i) (x : F.obj (K.X i)) :
      F.map (M.d j i) (F.map (inl i j hij) x) =
        F.map (inr i) (F.map (φ.f i) x) - F.map (inl k i hik) (F.map (K.d i k) x) := by
    rw [← comp, mappingCone.inl_v_d φ i j k hij hik, sub, comp, comp]
  have hinr (i j : ℤ) (x : F.obj (L.X i)) :
      F.map (M.d i j) (F.map (inr i) x) = F.map (inr j) (F.map (L.d i j) x) := by
    rw [← comp, ← comp]
    exact congr(F.map $(mappingCone.inr_f_d φ i j) x)
  have hfst (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (x : F.obj (M.X i)) :
      F.map (fst j k hjk) (F.map (M.d i j) x) = -F.map (K.d j k) (F.map (fst i j hij) x) := by
    rw [← comp, mappingCone.d_fst_v φ i j k hij hjk, neg, comp]
  have hsnd (i j : ℤ) (hij : i + 1 = j) (x : F.obj (M.X i)) :
      F.map (snd j) (F.map (M.d i j) x) =
        F.map (φ.f j) (F.map (fst i j hij) x) + F.map (L.d i j) (F.map (snd i) x) := by
    rw [← comp, mappingCone.d_snd_v φ i j hij, add, comp, comp]
  have h₁ (x : F.obj (K.X q)) : F.map (fst n q hq) (F.map (inl q n (by omega)) x) = x := by
    rw [← comp, mappingCone.inl_v_fst_v, one]
  have h₂ (x : F.obj (L.X n)) : F.map (fst n q hq) (F.map (inr n) x) = 0 := by
    rw [← comp, mappingCone.inr_f_fst_v, zer]
  have h₃ (x : F.obj (K.X q)) : F.map (snd n) (F.map (inl q n (by omega)) x) = 0 := by
    rw [← comp, mappingCone.inl_v_snd_v, zer]
  have h₄ (x : F.obj (L.X n)) : F.map (snd n) (F.map (inr n) x) = x := by
    rw [← comp, mappingCone.inr_f_snd_v, one]
  rw [exactAt_iff' _ p n q (by simp [← hp]) (by simp [hq]), ShortComplex.ab_exact_iff]
  refine ⟨fun h s y hs hy => ?_, fun H e he => ?_⟩
  · obtain ⟨e', he'⟩ := h (F.map (inl q n (by omega)) s - F.map (inr n) y) (by
      refine (map_sub (F.map (M.d n q)).hom _ _).trans ?_
      refine (congrArg₂ (· - ·) (hinl q n r _ (by omega) s) (hinr n q y)).trans ?_
      rw [hs, hy, map_zero, sub_zero, sub_self]
      rfl)
    have he₁ : F.map (M.d p n) e' = F.map (inl q n (by omega)) s - F.map (inr n) y := he'
    refine ⟨-F.map (fst p n hp) e', F.map (snd p) e', ?_, ?_⟩
    · have := hfst p n q hp hq e'
      rw [he₁, map_sub, h₁, h₂, sub_zero] at this
      rw [map_neg, this]
    · have := hsnd p n hp e'
      rw [he₁, map_sub, h₃, h₄, zero_sub] at this
      rw [map_neg, neg_eq_iff_eq_neg, neg_add, this]
      abel
  · have he₁ : F.map (M.d n q) e = 0 := he
    obtain ⟨s, z, hs, hz⟩ := H (F.map (fst n q hq) e) (-F.map (snd n) e) (by
      have := hfst n q r hq hr e
      rw [he₁, map_zero] at this
      exact neg_eq_zero.1 this.symm) (by
      have := hsnd n q hq e
      rw [he₁, map_zero] at this
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact this.symm)
    let e : F.obj (M.X n) := e
    let x : F.obj (M.X p) := F.map (inr p) z - F.map (inl n p (by omega)) s
    have hid := one e
    rw [← mappingCone.id_X φ n q hq, add, comp, comp] at hid
    have hx : F.map (M.d p n) x = e := by
      simp only [x]
      rw [map_sub, hinl n p q _ (by omega), hinr, hs, hz, map_add, map_neg]
      refine Eq.trans ?_ hid
      abel
    exact ⟨x, hx⟩

end Cone

section Cocone

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The second projection of the cocone is a null homotopy of the composite of the map with the
first, up to sign. -/
theorem δ_mappingCocone_snd : δ (-1) 0 (mappingCocone.snd φ) =
    -Cochain.ofHom (mappingCocone.fst φ ≫ φ) := by
  have h : mappingCocone.liftCochain φ (Cochain.ofHom (mappingCocone.fst φ))
      (mappingCocone.snd φ) (by simp) = Cochain.ofHom (𝟙 (mappingCocone φ)) := by
    ext p
    have e := mappingCocone.id_X φ p (p + -1) rfl
    refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) e.symm).trans ?_)
    rw [Preadditive.comp_add, mappingCocone.liftCochain_v_fst_f_assoc,
      mappingCocone.liftCochain_v_snd_v_assoc, Cochain.ofHom_v, e, Cochain.ofHom_v]
    rfl
  have h' := congrArg (δ 0 1) h
  rw [mappingCocone.δ_liftCochain _ _ _ _ 1 (zero_add 1), δ_ofHom, δ_ofHom, Cochain.zero_comp,
    zero_sub, neg_eq_zero] at h'
  have h'' := congrArg (fun a => a.comp (mappingCocone.snd φ) (show (1 : ℤ) + -1 = 0 by simp)) h'
  have e : (mappingCocone.inr φ).1.comp (mappingCocone.snd φ) (show (1 : ℤ) + -1 = 0 by simp) =
      Cochain.ofHom (𝟙 L) := by
    ext p
    rw [Cochain.comp_v _ _ _ p (p + 1) p rfl (by omega)]
    simp
  rw [Cochain.zero_comp, Cochain.comp_assoc _ _ _ _ (show (1 : ℤ) + -1 = 0 by simp) (by simp), e,
    Cochain.comp_id] at h''
  rw [Cochain.ofHom_comp]
  exact eq_neg_of_add_eq_zero_left h''

/-- The second component of the differential of the cocone. -/
theorem mappingCocone_d_snd (l m n : ℤ) (hm : l + 1 = m) (hn : m + 1 = n) :
    (mappingCocone φ).d m n ≫ (mappingCocone.snd φ).v n m (by omega) =
      -((mappingCocone.fst φ).f m ≫ φ.f m) -
        (mappingCocone.snd φ).v m l (by omega) ≫ L.d l m := by
  have h := Cochain.congr_v (δ_mappingCocone_snd φ) m m (add_zero m)
  rw [δ_v (-1) 0 (by simp) _ m m _ l n (by omega) hn, Int.negOnePow_zero, one_smul, Cochain.neg_v,
    Cochain.ofHom_v, comp_f] at h
  rw [← h]
  abel

end Cocone

section Tower

variable [HasLimitsOfShape (Discrete ℕ) C] (F : C ⥤ AddCommGrpCat.{w})
  [PreservesLimitsOfShape (Discrete ℕ) F] {J : ℕ → CochainComplex C ℤ}

/-- An element of the image of a product is a sequence of elements. -/
theorem bijective_piProj (n : ℤ) : Function.Bijective fun (y : F.obj ((piComplex J).X n)) (l : ℕ) =>
    F.map ((piProj J l).f n) y := by
  let D := (sequenceDiagram J).X n
  let h := isLimitOfPreserves (forget AddCommGrpCat.{w}) (isLimitOfPreserves F (limit.isLimit D))
  refine ⟨fun y y' hy => (Types.isLimitEquivSections h).injective
    (Subtype.ext (funext fun l => congrFun hy l.as)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := (Types.isLimitEquivSections h).surjective ⟨fun l => x l.as, by
    rintro ⟨i⟩ ⟨j⟩ f
    obtain rfl : i = j := Discrete.eq_of_hom f
    rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
    rfl⟩
  exact ⟨y, funext fun l => congrFun (congrArg Subtype.val hy) ⟨l⟩⟩

variable [F.Additive] (t : ∀ l, J (l + 1) ⟶ J l)

/-- If the cones of the transitions from `N` on are exact in a degree, so is that of the projection
of the homotopy limit of the tower to `J N`. -/
theorem exactAt_map_mappingCone_tower {N : ℕ} {n : ℤ} (h : ∀ l, N ≤ l →
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone (t l))).ExactAt n) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (mappingCone (mappingCocone.fst (piDiff t) ≫ piProj J N))).ExactAt n := by
  obtain ⟨p, q, r, hp, hq, hr⟩ : ∃ p q r : ℤ, p + 1 = n ∧ n + 1 = q ∧ q + 1 = r :=
    ⟨n - 1, n + 1, n + 1 + 1, by omega, rfl, rfl⟩
  have add {A B : C} (f g : A ⟶ B) (x : F.obj A) : F.map (f + g) x = F.map f x + F.map g x := by
    rw [F.map_add]; rfl
  have sub {A B : C} (f g : A ⟶ B) (x : F.obj A) : F.map (f - g) x = F.map f x - F.map g x := by
    rw [F.map_sub]; rfl
  have neg {A B : C} (f : A ⟶ B) (x : F.obj A) : F.map (-f) x = -F.map f x := by
    rw [F.map_neg]; rfl
  have zer {A B : C} (x : F.obj A) : F.map (0 : A ⟶ B) x = 0 := by
    rw [F.map_zero]; rfl
  have one {A : C} (x : F.obj A) : F.map (𝟙 A) x = x := by
    rw [F.map_id]; rfl
  have comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
      F.map (f ≫ g) x = F.map g (F.map f x) := by rw [F.map_comp]; rfl
  have nat {K L : CochainComplex C ℤ} (φ : K ⟶ L) (i j : ℤ) (x : F.obj (K.X i)) :
      F.map (L.d i j) (F.map (φ.f i) x) = F.map (φ.f j) (F.map (K.d i j) x) := by
    rw [← comp, ← comp, φ.comm]
  let D := piDiff t
  have hD (i : ℤ) (l : ℕ) (x : F.obj ((piComplex J).X i)) :
      F.map ((piProj J l).f i) (F.map (D.f i) x) =
        F.map ((piProj J l).f i) x - F.map ((t l).f i) (F.map ((piProj J (l + 1)).f i) x) := by
    have h := piLift_piProj (fun l => piProj J l - piProj J (l + 1) ≫ t l) l
    rw [← comp, ← comp, ← sub]
    exact congr(F.map $(congr(($h).f i)) x)
  refine (exactAt_map_mappingCone_iff _ F p n q r hp hq hr).2 fun s y hs hy => ?_
  let fs := F.map ((mappingCocone.fst D).f q) s
  let ss := F.map ((mappingCocone.snd D).v q n (by omega)) s
  let ps (l : ℕ) := F.map ((piProj J l).f q) fs
  let qs (l : ℕ) := F.map ((piProj J l).f n) ss
  have ha (l : ℕ) : F.map ((J l).d q r) (ps l) = 0 := by
    simp only [ps, fs]
    rw [nat, nat, hs, map_zero, map_zero]
  have hss : F.map ((piComplex J).d n q) ss = -F.map (D.f q) fs := by
    have := comp ((mappingCocone D).d q r) ((mappingCocone.snd D).v r q (by omega)) s
    rw [hs, map_zero, mappingCocone_d_snd D n q r hq hr, sub, neg, comp, comp] at this
    exact (sub_eq_zero.1 this).symm
  have hb (l : ℕ) : F.map ((J l).d n q) (qs l) = F.map ((t l).f q) (ps (l + 1)) - ps l := by
    simp only [qs]
    rw [nat, hss, map_neg, hD, neg_sub]
  obtain ⟨f, hfN, hf, hR⟩ := exists_sequence_of_rel (α := fun l => F.obj ((J l).X n))
    (P := fun l x => F.map ((J l).d n q) x = ps l)
    (R := fun l x x' => ∃ z : F.obj ((J l).X p), F.map ((t l).f n) x' = x + qs l +
      F.map ((J l).d p n) z) (N := N) (a := y) (hy.trans (comp _ _ _)) (fun l hl x hx => by
      obtain ⟨s', z, hs', hz⟩ := (exactAt_map_mappingCone_iff (t l) F p n q r hp hq hr).1 (h l hl)
        (ps (l + 1)) (x + qs l) (ha (l + 1)) (by rw [map_add, hx, hb]; abel)
      exact ⟨s', hs', z, hz⟩) (fun l hl x' hx' => by
      refine ⟨F.map ((t l).f n) x' - qs l, ?_, 0, ?_⟩
      · rw [map_sub, hb, nat, hx']; abel
      · rw [map_zero]; abel)
  choose z hz using hR
  obtain ⟨a, ha'⟩ := (bijective_piProj F n).2 f
  obtain ⟨b, hb'⟩ := (bijective_piProj F p).2 z
  replace ha' (l : ℕ) : F.map ((piProj J l).f n) a = f l := congrFun ha' l
  replace hb' (l : ℕ) : F.map ((piProj J l).f p) b = z l := congrFun hb' l
  let s' := F.map ((mappingCocone.inl D).v n n (add_zero n)) a +
    F.map ((mappingCocone.inr D).1.v p n hp) b
  have h₁ : F.map ((mappingCocone.fst D).f n) s' = a := by
    simp only [s']
    rw [map_add, ← comp, ← comp, mappingCocone.inl_v_fst_f, mappingCocone.inr_v_fst_f, one, zer,
      add_zero]
  have h₂ : F.map ((mappingCocone.snd D).v n p (by omega)) s' = b := by
    simp only [s']
    rw [map_add, ← comp, ← comp, mappingCocone.inl_v_snd_v, mappingCocone.inr_v_snd_v, one, zer,
      zero_add]
  have h₃ : F.map ((mappingCocone.fst D).f q) (F.map ((mappingCocone D).d n q) s') = fs :=
    (bijective_piProj F q).1 (funext fun l => by
      dsimp only
      rw [← nat, h₁, ← nat, ha' l, hf])
  have hs' : F.map ((mappingCocone.snd D).v q n (by omega)) (F.map ((mappingCocone D).d n q) s') =
      -F.map (D.f n) a - F.map ((piComplex J).d p n) b := by
    rw [← comp, mappingCocone_d_snd D p n q hp hq, sub, neg, comp, comp, h₁, h₂]
  have h₄ : F.map ((mappingCocone.snd D).v q n (by omega)) (F.map ((mappingCocone D).d n q) s') =
      ss := (bijective_piProj F n).1 (funext fun l => by
        dsimp only
        rw [hs', map_sub, map_neg, hD, ← nat, ha' l, ha' (l + 1),
          hb' l, hz]
        abel)
  refine ⟨s', 0, ?_, ?_⟩
  · have key (x : F.obj ((mappingCocone D).X q)) :
        F.map ((mappingCocone.inl D).v q q (add_zero q)) (F.map ((mappingCocone.fst D).f q) x) +
          F.map ((mappingCocone.inr D).1.v n q hq)
            (F.map ((mappingCocone.snd D).v q n (by omega)) x) = x := by
      rw [← comp, ← comp, ← add, mappingCocone.id_X D q n (by omega), one]
    rw [← key (F.map ((mappingCocone D).d n q) s'), h₃, h₄]
    exact key s
  · rw [map_zero, add_zero, comp_f, comp, h₁, ← hfN]
    exact ha' N

end Tower

end CochainComplex
