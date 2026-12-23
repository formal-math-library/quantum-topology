import Canon.AlgebraicTopology.Quasicategory.Operad.FunctionOperad
import Canon.AlgebraicTopology.Quasicategory.Operad.FunctionOperad.Sanity


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

local notation:max "𝚫" n:max => SSet.stdSimplex.obj n

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FunctionOperad

variable {O C E : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O} {qE : E ⟶ C}


variable (pO) in
abbrev evPair : (inertArrowCategory pO : SSet.{u}) ⟶ O ⊗ O :=
  lift ((inertArrowCategory pO).ι ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0))
    ((inertArrowCategory pO).ι ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1))

@[reassoc (attr := simp)]
theorem normSpanMap_fst {K N : SSet.{u}} {k : K ⟶ O} {π : N ⟶ O} (h : K ⟶ N)
    (hk : h ≫ π = k) :
    normSpanMap pO p h hk ≫ pullback.fst _ _ = pullback.fst _ _ := by
  unfold normSpanMap
  rw [pullback.lift_fst]
  simp

@[reassoc (attr := simp)]
theorem normSpanMap_snd {K N : SSet.{u}} {k : K ⟶ O} {π : N ⟶ O} (h : K ⟶ N)
    (hk : h ≫ π = k) :
    normSpanMap pO p h hk ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (h ⊗ₘ 𝟙 C) := by
  unfold normSpanMap
  rw [pullback.lift_snd]

@[reassoc (attr := simp)]
theorem normSpanMap_snd_snd {K N : SSet.{u}} {k : K ⟶ O} {π : N ⟶ O} (h : K ⟶ N)
    (hk : h ≫ π = k) :
    normSpanMap pO p h hk ≫ pullback.snd _ _ ≫ snd _ _ = pullback.snd _ _ ≫ snd _ _ := by
  rw [normSpanMap_snd_assoc]; simp

@[reassoc (attr := simp)]
theorem normSpanMap_snd_fst {K N : SSet.{u}} {k : K ⟶ O} {π : N ⟶ O} (h : K ⟶ N)
    (hk : h ≫ π = k) :
    normSpanMap pO p h hk ≫ pullback.snd _ _ ≫ fst _ _ = pullback.snd _ _ ≫ fst _ _ ≫ h := by
  rw [normSpanMap_snd_assoc]; simp

theorem normSpanMap_id {K : SSet.{u}} (k : K ⟶ O) (hk : 𝟙 K ≫ k = k) :
    normSpanMap pO p (𝟙 K) hk = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [normSpanMap_fst, Category.id_comp]
  · rw [normSpanMap_snd, Category.id_comp]; simp

@[reassoc]
theorem normSpanMap_comp {K L N : SSet.{u}} {k : K ⟶ O} {l : L ⟶ O} {π : N ⟶ O} (h : K ⟶ L)
    (hk : h ≫ l = k) (h' : L ⟶ N) (hl : h' ≫ π = l) :
    normSpanMap pO p h hk ≫ normSpanMap pO p h' hl =
      normSpanMap pO p (h ≫ h') (by rw [Category.assoc, hl, hk]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, normSpanMap_fst, normSpanMap_fst, normSpanMap_fst]
  · rw [Category.assoc, normSpanMap_snd, normSpanMap_snd, normSpanMap_snd_assoc]; simp

theorem normSpanMap_congr {K N : SSet.{u}} {k : K ⟶ O} {π : N ⟶ O} {h h' : K ⟶ N}
    (e : h = h') (hk : h ≫ π = k) (hk' : h' ≫ π = k) :
    normSpanMap pO p h hk = normSpanMap pO p h' hk' := by
  subst e; rfl

theorem hom_ext_simplex {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : ∀ (n : SimplexCategory) (w : stdSimplex.obj n ⟶ X), w ≫ f = w ≫ g) : f = g := by
  ext n z
  have := congrArg yonedaEquiv (H n.unop (yonedaEquiv.symm z))
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  exact this


variable (pO p qE)

def NmSimplex (n : SimplexCategory) : Type u :=
  { x : Σ σ : stdSimplex.obj n ⟶ O, normSpan pO p σ ⟶ E //
    x.2 ≫ qE = pullback.snd _ _ ≫ snd _ _ }

variable {pO p qE}

def NmSimplex.restrict {m n : SimplexCategory} (a : 𝚫 m ⟶ 𝚫 n)
    (x : NmSimplex pO p qE n) : NmSimplex pO p qE m :=
  ⟨⟨a ≫ x.1.1, normSpanMap pO p a rfl ≫ x.1.2⟩, by
    rw [Category.assoc, x.2, normSpanMap_snd_snd]⟩

theorem NmSimplex.ext' {n : SimplexCategory} {x y : NmSimplex pO p qE n} (h : x.1.1 = y.1.1)
    (h' : x.1.2 = normSpanMap pO p (𝟙 _) (by rw [Category.id_comp, h]) ≫ y.1.2) : x = y := by
  obtain ⟨⟨σ, F⟩, hF⟩ := x
  obtain ⟨⟨σ', F'⟩, hF'⟩ := y
  dsimp only at h h'
  subst h
  rw [normSpanMap_id, Category.id_comp] at h'
  subst h'
  rfl

theorem NmSimplex.ext'' {n : SimplexCategory} {x y : NmSimplex pO p qE n} (h : x.1.1 = y.1.1)
    (h' : ∀ (m : SimplexCategory) (v : 𝚫 m ⟶ normSpan pO p x.1.1)
      (v' : 𝚫 m ⟶ normSpan pO p y.1.1), v ≫ pullback.fst _ _ = v' ≫ pullback.fst _ _ →
        v ≫ pullback.snd _ _ = v' ≫ pullback.snd _ _ → v ≫ x.1.2 = v' ≫ y.1.2) : x = y := by
  obtain ⟨⟨σ, F⟩, hF⟩ := x
  obtain ⟨⟨σ', F'⟩, hF'⟩ := y
  dsimp only at h h'
  subst h
  have : F = F' := hom_ext_simplex fun m v => h' m v v rfl rfl
  subst this
  rfl

theorem NmSimplex.restrict_id {n : SimplexCategory} (x : NmSimplex pO p qE n) :
    x.restrict (𝟙 _) = x := by
  obtain ⟨⟨σ, F⟩, hF⟩ := x
  exact NmSimplex.ext' (Category.id_comp σ) (by dsimp only [NmSimplex.restrict])

theorem NmSimplex.restrict_restrict {k m n : SimplexCategory}
    (a : 𝚫 k ⟶ 𝚫 m) (b : 𝚫 m ⟶ 𝚫 n)
    (x : NmSimplex pO p qE n) : (x.restrict b).restrict a = x.restrict (a ≫ b) := by
  have h : ((x.restrict b).restrict a).1.1 = (x.restrict (a ≫ b)).1.1 :=
    (Category.assoc a b x.1.1).symm
  refine NmSimplex.ext' h ?_
  dsimp only [NmSimplex.restrict]
  refine (normSpanMap_comp_assoc a rfl b rfl x.1.2).trans ?_
  refine Eq.trans ?_ (normSpanMap_comp_assoc (𝟙 _) (by simp) (a ≫ b) rfl x.1.2).symm
  exact congrArg (· ≫ x.1.2) (normSpanMap_congr (by simp) _ _)

variable (pO p qE)

def nmCarrier : SSet.{u} where
  obj n := NmSimplex pO p qE n.unop
  map f := ↾fun x => NmSimplex.restrict (SSet.stdSimplex.map f.unop) x
  map_id _ := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (fun a => NmSimplex.restrict a x) (SSet.stdSimplex.map_id _)).trans
      (NmSimplex.restrict_id x)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (fun a => NmSimplex.restrict a x) (SSet.stdSimplex.map_comp _ _)).trans
      (NmSimplex.restrict_restrict _ _ x).symm

def nmProj : nmCarrier pO p qE ⟶ O where
  app n := ↾fun x => yonedaEquiv x.1.1
  naturality m n f := by
    ext x
    exact (yonedaEquiv_naturality f.unop x.1.1).symm

variable {pO p qE}

theorem yonedaEquiv_symm_nmProj {n : SimplexCategory} (x : NmSimplex pO p qE n) :
    (yonedaEquiv.symm x : stdSimplex.obj n ⟶ nmCarrier pO p qE) ≫ nmProj pO p qE = x.1.1 := by
  exact (yonedaEquiv_symm_comp (X := nmCarrier pO p qE) x _).trans
    (yonedaEquiv.symm_apply_apply _)

theorem yonedaEquiv_fst {n : SimplexCategory} (g : 𝚫 n ⟶ nmCarrier pO p qE) :
    (yonedaEquiv g : NmSimplex pO p qE n).1.1 = g ≫ nmProj pO p qE :=
  SSet.yonedaEquiv.injective rfl

theorem yonedaEquiv_comp_symm {m n : SimplexCategory} (a : 𝚫 m ⟶ 𝚫 n)
    (x : NmSimplex pO p qE n) :
    yonedaEquiv (a ≫ (yonedaEquiv.symm x : 𝚫 n ⟶ nmCarrier pO p qE)) = x.restrict a := by
  have ha : a = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv (yonedaEquiv a)) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map, Equiv.symm_apply_apply]
  obtain ⟨g, rfl⟩ : ∃ g, SSet.stdSimplex.map g = a := ⟨_, ha.symm⟩
  exact (yonedaEquiv_naturality g (SSet.yonedaEquiv.symm x : 𝚫 n ⟶ nmCarrier pO p qE)).symm.trans
    (congrArg (NmSimplex.restrict _)
      (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nmCarrier pO p qE) (n := n)) x))


variable (pO p) in
abbrev spanLift {m n : SimplexCategory} (σ : 𝚫 n ⟶ O) (a : 𝚫 m ⟶ 𝚫 n)
    (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C) (w : ι ≫ evPair pO = lift a c ≫ (σ ⊗ₘ p)) :
    𝚫 m ⟶ normSpan pO p σ :=
  pullback.lift ι (lift a c) w

@[reassoc (attr := simp)]
theorem spanLift_fst {m n : SimplexCategory} (σ : 𝚫 n ⟶ O) (a : 𝚫 m ⟶ 𝚫 n)
    (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C) (w : ι ≫ evPair pO = lift a c ≫ (σ ⊗ₘ p)) :
    spanLift pO p σ a ι c w ≫ pullback.fst _ _ = ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem spanLift_snd {m n : SimplexCategory} (σ : 𝚫 n ⟶ O) (a : 𝚫 m ⟶ 𝚫 n)
    (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C) (w : ι ≫ evPair pO = lift a c ≫ (σ ⊗ₘ p)) :
    spanLift pO p σ a ι c w ≫ pullback.snd _ _ = lift a c :=
  pullback.lift_snd _ _ _

theorem spanLift_eta {m n : SimplexCategory} {σ : 𝚫 n ⟶ O} (v : 𝚫 m ⟶ normSpan pO p σ)
    (w : (v ≫ pullback.fst _ _) ≫ evPair pO =
      lift (v ≫ pullback.snd _ _ ≫ fst _ _) (v ≫ pullback.snd _ _ ≫ snd _ _) ≫ (σ ⊗ₘ p)) :
    spanLift pO p σ _ _ _ w = v := by
  apply pullback.hom_ext
  · erw [spanLift_fst]
  · erw [spanLift_snd]; ext <;> simp

theorem spanLift_normSpanMap {m k n : SimplexCategory} (σ : 𝚫 n ⟶ O) (b : 𝚫 k ⟶ 𝚫 n)
    (a : 𝚫 m ⟶ 𝚫 k) (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C)
    (w : ι ≫ evPair pO = lift a c ≫ ((b ≫ σ) ⊗ₘ p))
    (w' : ι ≫ evPair pO = lift (a ≫ b) c ≫ (σ ⊗ₘ p)) :
    spanLift pO p (b ≫ σ) a ι c w ≫ normSpanMap pO p b rfl = spanLift pO p σ (a ≫ b) ι c w' := by
  apply pullback.hom_ext
  · erw [Category.assoc, normSpanMap_fst, spanLift_fst, spanLift_fst]
  · erw [Category.assoc, normSpanMap_snd, spanLift_snd_assoc, spanLift_snd]; ext <;> simp

theorem comp_spanLift {m' m n : SimplexCategory} (g : 𝚫 m' ⟶ 𝚫 m) (σ : 𝚫 n ⟶ O)
    (a : 𝚫 m ⟶ 𝚫 n) (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C)
    (w : ι ≫ evPair pO = lift a c ≫ (σ ⊗ₘ p))
    (w' : (g ≫ ι) ≫ evPair pO = lift (g ≫ a) (g ≫ c) ≫ (σ ⊗ₘ p)) :
    g ≫ spanLift pO p σ a ι c w = spanLift pO p σ (g ≫ a) (g ≫ ι) (g ≫ c) w' := by
  apply pullback.hom_ext
  · erw [Category.assoc, spanLift_fst, spanLift_fst]
  · erw [Category.assoc, spanLift_snd, spanLift_snd]; ext <;> simp

def NmSimplex.eval {m n : SimplexCategory} (x : NmSimplex pO p qE n) (a : 𝚫 m ⟶ 𝚫 n)
    (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C) (w : ι ≫ evPair pO = lift a c ≫ (x.1.1 ⊗ₘ p)) :
    E.obj (op m) :=
  yonedaEquiv (spanLift pO p x.1.1 a ι c w ≫ x.1.2)

theorem NmSimplex.eval_congr {m n : SimplexCategory} {x x' : NmSimplex pO p qE n} (hx : x = x')
    {a a' : 𝚫 m ⟶ 𝚫 n} (ha : a = a') {ι ι' : 𝚫 m ⟶ inertArrowCategory pO} (hι : ι = ι')
    {c c' : 𝚫 m ⟶ C} (hc : c = c') (w : ι ≫ evPair pO = lift a c ≫ (x.1.1 ⊗ₘ p)) :
    x.eval a ι c w = x'.eval a' ι' c' (by subst hx ha hι hc; exact w) := by
  subst hx ha hι hc; rfl

theorem NmSimplex.eval_restrict {m k n : SimplexCategory} (x : NmSimplex pO p qE n)
    (b : 𝚫 k ⟶ 𝚫 n) (a : 𝚫 m ⟶ 𝚫 k) (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C)
    (w : ι ≫ evPair pO = lift a c ≫ ((x.restrict b).1.1 ⊗ₘ p)) :
    (x.restrict b).eval a ι c w =
      x.eval (a ≫ b) ι c (by erw [w]; ext <;> simp [NmSimplex.restrict]) := by
  unfold NmSimplex.eval
  dsimp only [NmSimplex.restrict]
  exact congrArg (fun t => SSet.yonedaEquiv (t ≫ x.1.2)) (spanLift_normSpanMap _ _ _ _ _ _ _)

theorem NmSimplex.eval_map {m m' n : SimplexCategory} (f : m' ⟶ m) (x : NmSimplex pO p qE n)
    (a : 𝚫 m ⟶ 𝚫 n) (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C)
    (w : ι ≫ evPair pO = lift a c ≫ (x.1.1 ⊗ₘ p)) :
    E.map f.op (x.eval a ι c w) = x.eval (SSet.stdSimplex.map f ≫ a)
      (SSet.stdSimplex.map f ≫ ι) (SSet.stdSimplex.map f ≫ c)
      (by erw [Category.assoc, w, ← Category.assoc, comp_lift]) := by
  unfold NmSimplex.eval
  erw [yonedaEquiv_naturality, ← Category.assoc, comp_spanLift]

theorem NmSimplex.yonedaEquiv_symm_eval {m n : SimplexCategory} (x : NmSimplex pO p qE n)
    (a : 𝚫 m ⟶ 𝚫 n) (ι : 𝚫 m ⟶ inertArrowCategory pO) (c : 𝚫 m ⟶ C)
    (w : ι ≫ evPair pO = lift a c ≫ (x.1.1 ⊗ₘ p)) :
    yonedaEquiv.symm (x.eval a ι c w) = spanLift pO p x.1.1 a ι c w ≫ x.1.2 :=
  yonedaEquiv.symm_apply_apply _

abbrev tautSimplex {m : SimplexCategory} (w : 𝚫 m ⟶ normSpan pO p (nmProj pO p qE)) :
    NmSimplex pO p qE m :=
  yonedaEquiv (w ≫ pullback.snd _ _ ≫ fst _ _)

theorem tautSimplex_cond {m : SimplexCategory} (w : 𝚫 m ⟶ normSpan pO p (nmProj pO p qE)) :
    (w ≫ pullback.fst _ _) ≫ evPair pO =
      lift (𝟙 _) (w ≫ pullback.snd _ _ ≫ snd _ _) ≫ ((tautSimplex w).1.1 ⊗ₘ p) := by
  erw [tautSimplex, yonedaEquiv_fst, Category.assoc, pullback.condition]
  ext <;> simp

theorem tautSimplex_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (z : (normSpan pO p (nmProj pO p qE)).obj m) :
    tautSimplex (yonedaEquiv.symm ((normSpan pO p (nmProj pO p qE)).map f z) :
        𝚫 n.unop ⟶ normSpan pO p (nmProj pO p qE)) =
      (tautSimplex (yonedaEquiv.symm z : 𝚫 m.unop ⟶ _)).restrict (SSet.stdSimplex.map f.unop) := by
  erw [tautSimplex, tautSimplex, ← yonedaEquiv_symm_naturality_left_assoc,
    ← yonedaEquiv_comp_symm, Equiv.symm_apply_apply]
  rfl

variable (pO p qE) in
def nmTaut : normSpan pO p (nmProj pO p qE) ⟶ E where
  app m := ↾fun z => (tautSimplex (yonedaEquiv.symm z : 𝚫 m.unop ⟶ _)).eval (𝟙 _)
    (yonedaEquiv.symm z ≫ pullback.fst _ _) (yonedaEquiv.symm z ≫ pullback.snd _ _ ≫ snd _ _)
    (tautSimplex_cond _)
  naturality m n f := by
    ext z
    change NmSimplex.eval _ _ _ _ _ = E.map f (NmSimplex.eval _ _ _ _ _)
    have hz : (yonedaEquiv.symm ((normSpan pO p (nmProj pO p qE)).map f z) :
        𝚫 n.unop ⟶ normSpan pO p (nmProj pO p qE)) =
          SSet.stdSimplex.map f.unop ≫ yonedaEquiv.symm z :=
      (yonedaEquiv_symm_naturality_left f.unop z).symm
    refine ((NmSimplex.eval_congr (tautSimplex_map f z) rfl
      (by erw [hz, Category.assoc]) (by erw [hz, Category.assoc]) _).trans
      ((NmSimplex.eval_restrict _ _ _ _ _ _).trans ?_)).trans (NmSimplex.eval_map _ _ _ _ _ _).symm
    exact NmSimplex.eval_congr rfl (by simp only [Category.id_comp, Category.comp_id]; rfl)
      rfl rfl _

theorem comp_nmTaut {m : SimplexCategory} (w : 𝚫 m ⟶ normSpan pO p (nmProj pO p qE)) :
    w ≫ nmTaut pO p qE = yonedaEquiv.symm ((tautSimplex w).eval (𝟙 _) (w ≫ pullback.fst _ _)
      (w ≫ pullback.snd _ _ ≫ snd _ _) (tautSimplex_cond w)) := by
  apply yonedaEquiv.injective
  erw [Equiv.apply_symm_apply, yonedaEquiv_comp]
  change NmSimplex.eval _ _ _ _ _ = _
  exact NmSimplex.eval_congr (by erw [Equiv.symm_apply_apply]) rfl
    (by erw [Equiv.symm_apply_apply]) (by erw [Equiv.symm_apply_apply]) _

theorem comp_normSpanMap_nmTaut {m : SimplexCategory} {K : SSet.{u}} (g : K ⟶ nmCarrier pO p qE)
    {σ : K ⟶ O} (hg : g ≫ nmProj pO p qE = σ) (v : 𝚫 m ⟶ normSpan pO p σ)
    (w : (v ≫ pullback.fst _ _) ≫ evPair pO = lift (𝟙 _) (v ≫ pullback.snd _ _ ≫ snd _ _) ≫
      ((SSet.yonedaEquiv (v ≫ pullback.snd _ _ ≫ fst _ _ ≫ g) : NmSimplex pO p qE m).1.1 ⊗ₘ p)) :
    v ≫ normSpanMap pO p g hg ≫ nmTaut pO p qE =
      yonedaEquiv.symm ((SSet.yonedaEquiv (v ≫ pullback.snd _ _ ≫ fst _ _ ≫ g) :
        NmSimplex pO p qE m).eval (𝟙 _) _ _ w) := by
  refine (Category.assoc _ _ _).symm.trans
    ((comp_nmTaut _).trans (congrArg SSet.yonedaEquiv.symm ?_))
  exact NmSimplex.eval_congr
    (congrArg SSet.yonedaEquiv (by simp only [Category.assoc, normSpanMap_snd_fst])) rfl
    (by simp only [Category.assoc, normSpanMap_fst])
    (by simp only [Category.assoc, normSpanMap_snd_snd]) _


def liftSimplex {n : SimplexCategory} {K : SSet.{u}} (k : K ⟶ O) (F : normSpan pO p k ⟶ E)
    (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) (t : 𝚫 n ⟶ K) : NmSimplex pO p qE n :=
  ⟨⟨t ≫ k, normSpanMap pO p t rfl ≫ F⟩, by rw [Category.assoc, hF, normSpanMap_snd_snd]⟩

theorem liftSimplex_comp {m n : SimplexCategory} {K : SSet.{u}} (k : K ⟶ O)
    (F : normSpan pO p k ⟶ E) (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) (a : 𝚫 m ⟶ 𝚫 n)
    (t : 𝚫 n ⟶ K) (t' : 𝚫 m ⟶ K) (ht : t' = a ≫ t) :
    liftSimplex k F hF t' = (liftSimplex k F hF t).restrict a := by
  subst ht
  have h : (liftSimplex k F hF (a ≫ t)).1.1 = ((liftSimplex k F hF t).restrict a).1.1 :=
    Category.assoc a t k
  refine NmSimplex.ext' h ?_
  dsimp only [NmSimplex.restrict, liftSimplex]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (normSpanMap_comp_assoc a rfl t rfl F)).symm
  refine Eq.trans ?_ (normSpanMap_comp_assoc (𝟙 _) (by simp) (a ≫ t) rfl F).symm
  exact congrArg (· ≫ F) (normSpanMap_congr (by simp) _ _)

theorem spanLift_diag {m : SimplexCategory} {K : SSet.{u}} (k : K ⟶ O) (t : 𝚫 m ⟶ K)
    (v : 𝚫 m ⟶ normSpan pO p k) (ht : v ≫ pullback.snd _ _ ≫ fst _ _ = t)
    (w : (v ≫ pullback.fst _ _) ≫ evPair pO =
      lift (𝟙 _) (v ≫ pullback.snd _ _ ≫ snd _ _) ≫ ((t ≫ k) ⊗ₘ p)) :
    spanLift pO p (t ≫ k) (𝟙 _) _ _ w ≫ normSpanMap pO p t rfl = v := by
  subst ht
  apply pullback.hom_ext
  · rw [Category.assoc, normSpanMap_fst, spanLift_fst]
  · rw [Category.assoc, normSpanMap_snd, spanLift_snd_assoc]; ext <;> simp

def nmLift {K : SSet.{u}} (k : K ⟶ O) (F : normSpan pO p k ⟶ E)
    (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) : K ⟶ nmCarrier pO p qE where
  app n := ↾fun y => liftSimplex k F hF (yonedaEquiv.symm y : 𝚫 n.unop ⟶ K)
  naturality m n f := by
    ext y
    exact liftSimplex_comp k F hF _ _ _ (yonedaEquiv_symm_naturality_left f.unop y).symm

theorem nmLift_proj {K : SSet.{u}} (k : K ⟶ O) (F : normSpan pO p k ⟶ E)
    (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) : nmLift k F hF ≫ nmProj pO p qE = k := by
  ext n y
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ k) = k.app n y
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]

theorem yonedaEquiv_comp_nmLift {n : SimplexCategory} {K : SSet.{u}} (k : K ⟶ O)
    (F : normSpan pO p k ⟶ E) (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) (t : 𝚫 n ⟶ K) :
    (SSet.yonedaEquiv (t ≫ nmLift k F hF) : NmSimplex pO p qE n) = liftSimplex k F hF t := by
  rw [yonedaEquiv_comp]
  exact congrArg (liftSimplex k F hF) (SSet.yonedaEquiv.symm_apply_apply t)

theorem nmLift_taut {K : SSet.{u}} (k : K ⟶ O) (F : normSpan pO p k ⟶ E)
    (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) :
    normSpanMap pO p (nmLift k F hF) (nmLift_proj k F hF) ≫ nmTaut pO p qE = F := by
  apply hom_ext_simplex
  intro m v
  have hx := yonedaEquiv_comp_nmLift k F hF (v ≫ pullback.snd _ _ ≫ fst _ _)
  simp only [Category.assoc] at hx
  refine (comp_normSpanMap_nmTaut _ _ v ?_).trans ?_
  · rw [hx]
    simp only [liftSimplex, Category.assoc]
    rw [pullback.condition]
    ext <;> simp
  · rw [NmSimplex.eval_congr hx rfl rfl rfl, NmSimplex.yonedaEquiv_symm_eval]
    dsimp only [liftSimplex]
    rw [← Category.assoc]
    exact congrArg (· ≫ F) (spanLift_diag k _ v rfl _)

theorem nmLift_unique {K : SSet.{u}} (k : K ⟶ O) (F : normSpan pO p k ⟶ E)
    (hF : F ≫ qE = pullback.snd _ _ ≫ snd _ _) (h : K ⟶ nmCarrier pO p qE)
    (hk : h ≫ nmProj pO p qE = k) (e : normSpanMap pO p h hk ≫ nmTaut pO p qE = F) :
    h = nmLift k F hF := by
  apply hom_ext_simplex
  intro n t
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp_nmLift]
  have h1 : (SSet.yonedaEquiv (t ≫ h) : NmSimplex pO p qE n).1.1 = (liftSimplex k F hF t).1.1 := by
    rw [yonedaEquiv_fst, Category.assoc, hk]; rfl
  refine NmSimplex.ext'' h1 ?_
  intro m v v' hfst hsnd
  subst e
  have key : ∀ v'' : 𝚫 m ⟶ normSpan pO p k, v'' ≫ pullback.fst _ _ = v ≫ pullback.fst _ _ →
      v'' ≫ pullback.snd _ _ ≫ snd _ _ = v ≫ pullback.snd _ _ ≫ snd _ _ →
      v'' ≫ pullback.snd _ _ ≫ fst _ _ = v ≫ pullback.snd _ _ ≫ fst _ _ ≫ t →
      v ≫ (SSet.yonedaEquiv (t ≫ h) : NmSimplex pO p qE n).1.2 =
        v'' ≫ normSpanMap pO p h hk ≫ nmTaut pO p qE := by
    intro v'' h₁ h₂ h₃
    refine Eq.trans ?_ (comp_normSpanMap_nmTaut h hk v'' ?_).symm
    · have h₄ : v'' ≫ pullback.snd _ _ ≫ fst _ _ ≫ h =
          (v ≫ pullback.snd _ _ ≫ fst _ _) ≫ t ≫ h := by
        simp only [← Category.assoc] at h₃ ⊢
        rw [h₃]
      have hx : (SSet.yonedaEquiv (v'' ≫ pullback.snd _ _ ≫ fst _ _ ≫ h) : NmSimplex pO p qE m) =
          (SSet.yonedaEquiv (t ≫ h) : NmSimplex pO p qE n).restrict
            (v ≫ pullback.snd _ _ ≫ fst _ _) := by
        have := yonedaEquiv_comp_symm (v ≫ pullback.snd _ _ ≫ fst _ _)
          (SSet.yonedaEquiv (t ≫ h) : NmSimplex pO p qE n)
        erw [Equiv.symm_apply_apply] at this
        exact (congrArg SSet.yonedaEquiv h₄).trans this
      refine Eq.symm ((congrArg SSet.yonedaEquiv.symm ((NmSimplex.eval_congr hx rfl h₁ h₂ _).trans
        ((NmSimplex.eval_restrict _ _ _ _ _ _).trans
          (NmSimplex.eval_congr rfl (Category.id_comp _) rfl rfl _)))).trans ?_)
      exact (NmSimplex.yonedaEquiv_symm_eval _ _ _ _ _).trans
        (congrArg (· ≫ _) (spanLift_eta v _))
    · rw [yonedaEquiv_fst]
      simp only [Category.assoc, hk]
      rw [pullback.condition]
      ext <;> simp
  dsimp only [liftSimplex]
  refine (key (v' ≫ normSpanMap pO p t rfl) ?_ ?_ ?_).trans (Category.assoc _ _ _)
  · erw [Category.assoc, normSpanMap_fst]
    exact hfst.symm
  · have := congrArg (· ≫ snd _ _) hsnd
    simp only [Category.assoc] at this
    exact (Category.assoc _ _ _).trans
      ((congrArg (v' ≫ ·) (normSpanMap_snd_snd t rfl)).trans this.symm)
  · have := congrArg (· ≫ fst _ _ ≫ t) hsnd
    simp only [Category.assoc] at this
    exact (Category.assoc _ _ _).trans
      ((congrArg (v' ≫ ·) (normSpanMap_snd_fst t rfl)).trans this.symm)

variable (pO p qE) in
def relativeNorm : RelativeNorm pO p qE where
  carrier := nmCarrier pO p qE
  proj := nmProj pO p qE
  taut := nmTaut pO p qE
  taut_over := by
    apply hom_ext_simplex
    intro m v
    rw [← Category.assoc, comp_nmTaut, NmSimplex.yonedaEquiv_symm_eval, Category.assoc,
      (tautSimplex v).2, spanLift_snd_assoc]
    simp
  universal K k F hF := ⟨nmLift k F hF, ⟨nmLift_proj k F hF, nmLift_taut k F hF⟩,
    fun h ⟨hk, e⟩ => nmLift_unique k F hF h hk e⟩

def relativeNorm_funComm :
    RelativeNorm (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})
      (pullback.fst (𝟙 finPointedNerve.{0}) (fst finPointedNerve.{0} Δ[1])) :=
  relativeNorm _ _ _


section Norm

open MonoidalClosed

theorem isCategoricalEquivalence_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    IsCategoricalEquivalence e.hom := fun A => by
  let i : EnrichedCategory.Hom (V := SSet.{u}) A X ≅
      EnrichedCategory.Hom (V := SSet.{u}) A Y :=
    { hom := eHomWhiskerLeft SSet A e.hom
      inv := eHomWhiskerLeft SSet A e.inv
      hom_inv_id := by rw [← eHomWhiskerLeft_comp, e.hom_inv_id, eHomWhiskerLeft_id]
      inv_hom_id := by rw [← eHomWhiskerLeft_comp, e.inv_hom_id, eHomWhiskerLeft_id] }
  exact (Cat.equivOfIso (hoFunctor.mapIso i)).isEquivalence_functor

theorem isCocartesianEdge_of_iso {P X S : SSet.{u}} (f : P ≅ X) (q : X ⟶ S) {e : P _⦋1⦌}
    (he : IsCocartesianEdge (f.hom ≫ q) e) : IsCocartesianEdge q (f.hom.app _ e) := by
  intro n σ τ hσ sq
  have sq' : CommSq (σ ≫ f.inv) Λ[n + 2, 0].ι (f.hom ≫ q) τ :=
    ⟨by rw [Category.assoc, f.inv_hom_id_assoc, sq.w]⟩
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ f.inv) τ (by
    change f.inv.app _ (σ.app _ _) = e
    rw [hσ]
    exact Iso.hom_inv_id_app_apply _ _ _) sq'
  exact ⟨⟨{ l := l.l ≫ f.hom
            fac_left := by rw [← Category.assoc, l.fac_left, Category.assoc, f.inv_hom_id,
              Category.comp_id]
            fac_right := by rw [Category.assoc, l.fac_right] }⟩⟩

theorem isInertOver_of_iso {P X : SSet.{u}} (f : P ≅ X) (q : X ⟶ finPointedNerve.{u})
    {e : P _⦋1⦌} (he : IsInertOver (f.hom ≫ q) e) : IsInertOver q (f.hom.app _ e) :=
  ⟨he.1, isCocartesianEdge_of_iso f q he.2⟩

variable {S Q A B Z : SSet.{u}}

theorem homOfVertex_pre (h : B ⟶ A) (w : ((ihom A).obj Q) _⦋0⦌) :
    homOfVertex (((pre h).app Q).app _ w) = h ≫ homOfVertex w := by
  unfold homOfVertex
  rw [← yonedaEquiv_symm_comp, uncurry_pre_app]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

theorem pre_app_vertex (h : B ⟶ A) (fA : A ⟶ S) :
    ((pre h).app S).app _ (yonedaEquiv (curry (fst A Δ[0] ≫ fA))) =
      yonedaEquiv (curry (fst B Δ[0] ≫ h ≫ fA)) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply, curry_pre_app]
  congr 1

theorem uncurry_fiber_comp {fB : B ⟶ S} {q : Q ⟶ S} (φ : Z ⟶ relativeFunctorSpace fB q) :
    uncurry (φ ≫ pullback.fst _ _) ≫ q = fst B Z ≫ fB := by
  rw [← uncurry_natural_right, Category.assoc, pullback.condition]
  have : φ ≫ pullback.snd _ _ ≫ const (X := Δ[0])
      (yonedaEquiv (curry (fst B Δ[0] ≫ fB))) =
      stdSimplex.isTerminalObj₀.from Z ≫ curry (fst B Δ[0] ≫ fB) := by
    have e : curry (fst B Δ[0] ≫ fB) = const (yonedaEquiv (curry (fst B Δ[0] ≫ fB))) := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    conv_rhs => rw [e]
    rfl
  rw [this, uncurry_natural_left, uncurry_curry]
  simp

def preFiber (q : Q ⟶ S) {fA : A ⟶ S} {fB : B ⟶ S} (h : B ⟶ A) (hh : h ≫ fA = fB) :
    relativeFunctorSpace fA q ⟶ relativeFunctorSpace fB q :=
  pullback.lift (pullback.fst _ _ ≫ (pre h).app Q) (pullback.snd _ _) (by
    rw [Category.assoc, pre_comm_ihom_map, ← Category.assoc, pullback.condition, Category.assoc,
      const_comp, pre_app_vertex, hh])

@[reassoc (attr := simp)]
theorem preFiber_fst (q : Q ⟶ S) {fA : A ⟶ S} {fB : B ⟶ S} (h : B ⟶ A) (hh : h ≫ fA = fB) :
    preFiber q h hh ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre h).app Q :=
  pullback.lift_fst _ _ _

theorem toHom_preFiber (q : Q ⟶ S) {fA : A ⟶ S} {fB : B ⟶ S} (h : B ⟶ A) (hh : h ≫ fA = fB)
    (v : (relativeFunctorSpace fA q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((preFiber q h hh).app _ v) = h ≫ relativeFunctorSpace.toHom v := by
  unfold relativeFunctorSpace.toHom
  rw [← homOfVertex_pre]
  change homOfVertex ((preFiber q h hh ≫ pullback.fst _ _).app _ v) = _
  rw [preFiber_fst]
  rfl

theorem preFiber_comp (q : Q ⟶ S) {fA : A ⟶ S} {fB : B ⟶ S} {fZ : Z ⟶ S} (h : B ⟶ A)
    (hh : h ≫ fA = fB) (h' : Z ⟶ B) (hh' : h' ≫ fB = fZ) (k : Z ⟶ A) (hk : h' ≫ h = k)
    (hk' : k ≫ fA = fZ) :
    preFiber q h hh ≫ preFiber q h' hh' = preFiber q k hk' := by
  subst hk
  apply pullback.hom_ext
  · simp [pre_map]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem preFiber_id (q : Q ⟶ S) {fA : A ⟶ S} (k : A ⟶ A) (hk : k = 𝟙 A) (hk' : k ≫ fA = fA) :
    preFiber q k hk' = 𝟙 _ := by
  subst hk
  apply pullback.hom_ext
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

def preAlg (q : Q ⟶ S) {fA : A ⟶ S} {fB : B ⟶ S} (h : B ⟶ A) (hh : h ≫ fA = fB)
    {IA : A _⦋1⦌ → Prop} {IB : B _⦋1⦌ → Prop} {IQ IQ' : Q _⦋1⦌ → Prop}
    (hI : ∀ e, IB e → IA (h.app _ e)) (hQ : ∀ e, IQ e → IQ' e) :
    (edgePreservingFunctors fA q IA IQ : SSet.{u}) ⟶ edgePreservingFunctors fB q IB IQ' :=
  Subcomplex.lift ((edgePreservingFunctors fA q IA IQ).ι ≫ preFiber q h hh) (by
    rintro m _ ⟨x, rfl⟩
    refine InfinityOperad.Aux.mem_largestWith_of_forall fun g e he => ?_
    have hx := InfinityOperad.Aux.of_mem_largestWith
      ((edgePreservingFunctors fA q IA IQ).map g.op x.2)
    change IQ' (relativeFunctorSpace.toHom
      ((relativeFunctorSpace fB q).map g.op ((preFiber q h hh).app _ x.1)) |>.app _ e)
    rw [← NatTrans.naturality_apply, toHom_preFiber]
    exact hQ _ (hx _ (hI e he)))

@[reassoc (attr := simp)]
theorem preAlg_ι (q : Q ⟶ S) {fA : A ⟶ S} {fB : B ⟶ S} (h : B ⟶ A) (hh : h ≫ fA = fB)
    {IA : A _⦋1⦌ → Prop} {IB : B _⦋1⦌ → Prop} {IQ IQ' : Q _⦋1⦌ → Prop}
    (hI : ∀ e, IB e → IA (h.app _ e)) (hQ : ∀ e, IQ e → IQ' e) :
    preAlg q h hh hI hQ ≫ (edgePreservingFunctors fB q IB IQ').ι =
      (edgePreservingFunctors fA q IA IQ).ι ≫ preFiber q h hh :=
  rfl

def pullbackIdIso {X O : SSet.{u}} (g : X ⟶ O) : pullback g (𝟙 O) ≅ X where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 X) g (by simp)
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.condition,
      Category.comp_id])
  inv_hom_id := pullback.lift_fst _ _ _

theorem isCocartesianEdge_id' {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ
                        fac_left := by simpa only [Category.comp_id] using sq.w.symm
                        fac_right := by simp only [Category.comp_id] }⟩⟩

theorem isNorm_id {O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} (hO : IsInfinityOperad pO)
    (r : Q ⟶ O) (hr : IsIsofibration r) (hQ : IsInfinityOperad (r ≫ pO))
    (hrI : ∀ e, IsInertOver (r ≫ pO) e → IsInertOver pO (r.app _ e)) :
    IsNorm pO (𝟙 O) r r (pullback.fst r (𝟙 O)) where
  monoidal := ⟨hO,
    ⟨MorphismProperty.id_mem _ _, fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge_id' g⟩⟩,
    by simpa only [Category.id_comp] using hO,
    fun e he => by simpa only [NatTrans.id_app, id_apply, Category.id_comp] using he⟩
  isofibration := ⟨hr, hr⟩
  operad := ⟨by simpa only [Category.id_comp] using hQ, hQ⟩
  inert := ⟨fun e he => by
    simpa only [Category.id_comp] using hrI e (by simpa only [Category.id_comp] using he), hrI⟩
  over := by rw [pullback.condition, Category.comp_id]
  universal O'' pO'' g _ hg := by
    intro A B
    have hproj : pullback.snd g (𝟙 O) ≫ 𝟙 O ≫ pO = (pullbackIdIso g).hom ≫ pO'' := by
      rw [Category.id_comp, ← Category.comp_id (pullback.snd g (𝟙 O)), ← pullback.condition,
        Category.assoc, hg.1]
      rfl
    have hI : ∀ e, IsInertOver (pullback.snd g (𝟙 O) ≫ 𝟙 O ≫ pO) e →
        IsInertOver pO'' ((pullbackIdIso g).hom.app _ e) := fun e he =>
      isInertOver_of_iso (pullbackIdIso g) pO'' (by rwa [hproj] at he)
    have hI' : ∀ e, IsInertOver pO'' e →
        IsInertOver (pullback.snd g (𝟙 O) ≫ 𝟙 O ≫ pO) ((pullbackIdIso g).inv.app _ e) :=
      fun e he => by
        rw [hproj]
        refine isInertOver_of_iso (pullbackIdIso g).symm _ ?_
        simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using he
    have hQ₁ : ∀ e, IsInertOver (r ≫ pO) e → IsInertOver (r ≫ 𝟙 O ≫ pO) e := fun e he => by
      rwa [Category.id_comp]
    have hQ₂ : ∀ e, IsInertOver (r ≫ 𝟙 O ≫ pO) e → IsInertOver (r ≫ pO) e := fun e he => by
      rwa [Category.id_comp] at he
    have hf : (pullbackIdIso g).hom ≫ g = pullback.snd g (𝟙 O) := by
      rw [← Category.comp_id (pullback.snd g (𝟙 O)), ← pullback.condition]; rfl
    have hj : (pullbackIdIso g).inv ≫ pullback.snd g (𝟙 O) = g := pullback.lift_snd _ _ _
    let θ : (A : SSet.{u}) ⟶ B := preAlg r (pullbackIdIso g).hom hf hI hQ₁
    let θ' : (B : SSet.{u}) ⟶ A := preAlg r (pullbackIdIso g).inv hj hI' hQ₂
    have hθ : uncurry (θ ≫ B.ι ≫ pullback.fst ((ihom (pullback g (𝟙 O))).map r) _) =
        (pullback.fst g (𝟙 O) ▷ _) ≫
          (O'' ◁ (A.ι ≫ pullback.fst ((ihom O'').map r) _)) ≫ (ihom.ev O'').app Q := by
      rw [preAlg_ι_assoc, preFiber_fst, ← Category.assoc, uncurry_pre_app, uncurry_eq]
      rfl
    refine ⟨θ, ⟨pullback.lift _ (fst _ _ ≫ pullback.snd g (𝟙 O)) ?_, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _, by rw [hθ, pullback.lift_fst]⟩, ?_⟩
    · rw [← hθ, Category.comp_id, ← Category.assoc, uncurry_fiber_comp]
    · let e : (A : SSet.{u}) ≅ B :=
        { hom := θ
          inv := θ'
          hom_inv_id := by
            rw [← cancel_mono A.ι, Category.assoc, preAlg_ι, preAlg_ι_assoc,
              preFiber_comp _ _ _ _ _ (𝟙 _) (pullbackIdIso g).inv_hom_id (Category.id_comp _),
              preFiber_id _ _ rfl]
            exact (Category.comp_id _).trans (Category.id_comp _).symm
          inv_hom_id := by
            rw [← cancel_mono B.ι, Category.assoc, preAlg_ι, preAlg_ι_assoc,
              preFiber_comp _ _ _ _ _ (𝟙 _) (pullbackIdIso g).hom_inv_id (Category.id_comp _),
              preFiber_id _ _ rfl]
            exact (Category.comp_id _).trans (Category.id_comp _).symm }
      exact isCategoricalEquivalence_of_iso e

theorem isInfinityOperad_comm : IsInfinityOperad (𝟙 finPointedNerve.{u}) := by
  refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id' g⟩, ?_,
    ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa only [Category.comp_id] using h₀, by simp only [Category.comp_id],
      fun i => ⟨τ i, by simpa only [Category.comp_id] using hσ i, by simp only [Category.comp_id],
        hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl,
        isCocartesianEdge_id' _⟩⟩

theorem isNorm_comm :
    IsNorm (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})
      (𝟙 finPointedNerve.{0}) (pullback.fst (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})) :=
  isNorm_id isInfinityOperad_comm _ ⟨MorphismProperty.id_mem _ _, fun _ e he hi => ⟨e, he, rfl, hi⟩⟩
    (by simpa only [Category.id_comp] using isInfinityOperad_comm)
    (fun e he => by simpa only [Category.id_comp, NatTrans.id_app, id_apply] using he)

end Norm



namespace NatModel

section Arrows
variable {D : Type} [Category.{0} D]

theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp

theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

def IsStrongCocart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa [Fin.ext_iff] using congrArg Fin.val h

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ 0) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    A σ a b hab ⟨j, h0, ha, hb⟩ ≫ A σ b c hbc ⟨j, h0, hb, hc⟩ =
      A σ a c (hab.trans hbc) ⟨j, h0, ha, hc⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp a b c hab hbc) ⟨j, h0, fun k => by
    fin_cases k; exacts [ha.symm, hb.symm, hc.symm]⟩
  have h01 := ar_eq_A σ T 0 1 (by decide) ⟨j, h0, ha, hb⟩
  have h12 := ar_eq_A σ T 1 2 (by decide) ⟨j, h0, hb, hc⟩
  have h02 := ar_eq_A σ T 0 2 (by decide) ⟨j, h0, ha, hc⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((σ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
    have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
  have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm01 : ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', one_ne_two'.symm⟩
  have hA01 : IsStrongCocart P (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine hf.of_arrow ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1)
      hm01).symm.trans ?_)
    have he : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) hm01 :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [← he, hσ]
    rfl
  let β : ∀ b, (1 : Fin (n + 3)) ≤ b → (P.obj (V σ 1) ⟶ P.obj (V σ b)) := fun b hb =>
    eqToHom (PV 1) ≫ G.map (homOfLE hb) ≫ eqToHom (PV b).symm
  have hmb : ∀ b : Fin (n + 3), ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ b := fun b =>
    ⟨jOf b, jOf_ne_zero b, jOf_ne_zero b, jOf_ne b⟩
  have hex : ∀ b (hb : (1 : Fin (n + 3)) ≤ b), ∃! h : V σ 1 ⟶ V σ b,
      A σ 0 1 (Fin.zero_le 1) hm01 ≫ h = A σ 0 b (Fin.zero_le b) (hmb b) ∧
        P.map h = β b hb := by
    intro b hb
    refine hA01 _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (hPA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if ha : a = 1 then eqToHom (congrArg (V σ) ha) ≫ H b (ha ▸ hab) ≫ 𝟙 _
    else A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩
  have L1 : ∀ b hb, L 1 b hb = H b hb := fun b hb => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have L2 : ∀ a b hab (ha : a ≠ 1), L a b hab =
      A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩ := fun a b hab ha => by
    simp only [L, dif_neg ha]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases ha : a = 1
    · subst ha
      rw [L1]
      refine ((hH b hab).2 _ ⟨A_comp σ 0 1 b (Fin.zero_le 1) hab j hj0 hj0 hja hjb,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab ha]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases ha : a = 1
    · subst ha
      rw [L1, (hH b hab).1.2, arrow_conj]
    · rw [L2 a b hab ha]; exact hPA _ _ _ _
  have key0 : ∀ b c (hbc : b ≤ c), A σ 0 b (Fin.zero_le b) (hmb b) ≫ L b c hbc =
      A σ 0 c (Fin.zero_le c) (hmb c) := by
    intro b c hbc
    by_cases hb : b = 1
    · subst hb
      rw [L1]; exact (hH c hbc).1.1
    · rw [L2 b c hbc hb]
      exact A_comp σ 0 b c _ hbc (jOf c) (jOf_ne_zero c) (jOf_ne_zero c) (jOf_ne_of hb hbc)
        (jOf_ne c)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = 1
        · subst ha
          rw [L1]
          refine ((hH 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases ha : a = 1
        · subst ha
          rw [L1, L1]
          refine ((hH c _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hH b hab).1.1]; exact key0 b c hbc
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) _ ?_ (PL b c hbc)).trans ?_
            · rw [← L1 b hab]; exact PL 1 b hab
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = 1
          · subst hb
            obtain rfl := eq_zero_of_le_one ha hab
            rw [L2 0 c _ ha, L2 0 1 _ ha, L1]
            exact (hH c hbc).1.1.symm
          · rw [L2 a b hab ha, L2 b c hbc hb, L2 a c _ ha]
            exact (A_comp σ a b c hab hbc (jOf c) (jOf_ne_zero c) (jOf_ne_of ha (hab.trans hbc))
              (jOf_ne_of hb hbc) (jOf_ne c)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm l) ?_ ?_)
  · ext m t
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨d⟩ := m
    obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    show (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext (fun k => (obj_eq σ t k).symm) (fun k k' φ => ?_)
    have hjk : ∀ k, j ≠ t.1 k := fun k h => hj ⟨k, h.symm⟩
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (LA (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 (leOfHom φ)) j hj0 (hjk k)
        (hjk k'))).trans (ar_eq_A σ t k k' (leOfHom φ) ⟨j, hj0, hjk k, hjk k'⟩).symm)
    exact h
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun a => PV a) (fun a b φ => ?_)
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (PL a b (leOfHom φ))
    exact h

end Lift


section Transfer

def up (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

def down (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (X : SSet.{0}) : up X ≫ down X = 𝟙 X := rfl

theorem down_up (X : SSet.{0}) : down X ≫ up X = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (h : IsCocartesianEdge p e) : IsCocartesianEdge (p ≫ up Y) e := by
  intro n σ τ he sq
  have w : σ ≫ p = Λ[n + 2, 0].ι ≫ τ ≫ down Y := by
    rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, up_down, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ down Y) he ⟨w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk l.l l.fac_left (by
    rw [← Category.assoc, l.fac_right, Category.assoc, down_up, Category.comp_id]))

end Transfer


section NerveExt
variable {D : Type} [Category.{0} D]

theorem nerve_hom_ext {X : SSet.{0}} {f g : X ⟶ nerve D}
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h0 : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v := fun v => by
    have := congrArg ((nerve D).δ 0) (h (X.σ 0 v))
    simp only [SimplicialObject.δ] at this
    rwa [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← SimplicialObject.δ,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl, SSet.δ_comp_σ_self_apply] at this
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m => ?_
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    exact Path.ext₀ (congrArg (fun y => ((Nerve.strictSegal D).spineEquiv 0 y).vertex 0) (h0 x))
  | succ m =>
    refine Path.ext' fun i => ?_
    change (nerve D).map _ (f.app _ x) = (nerve D).map _ (g.app _ x)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _

theorem nerve_simplex_ext {m : ℕ} {f g : Δ[m] ⟶ nerve D} (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ i : Fin m, stdSimplex.objMk (SimplexCategory.mkOfSucc i).toOrderHom ∈ S.obj _)
    (hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌)) (h : S.ι ≫ f = S.ι ≫ g) : f = g := by
  have key : ∀ {d : ℕ} (t : Δ[m] _⦋d⦌), t ∈ S.obj _ → f.app _ t = g.app _ t := fun t ht =>
    congrArg (fun φ => φ.app _ ⟨t, ht⟩) h
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    refine Path.ext₀ ?_
    show (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (key _ ?_)
    convert hS0 using 1
    exact stdSimplex.obj₀Equiv.injective (Fin.ext (by simp))
  | succ m =>
    refine Path.ext' fun i => ?_
    show (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact key _ (hS i)

end NerveExt

section Inner

theorem vertex_mem_horn {n : ℕ} (i j : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm j ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  have : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_contra hne
    push Not at hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    have h2 := hne ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  obtain ⟨k, hki, hkj⟩ := this
  refine ⟨k, hki, fun ⟨a, ha⟩ => hkj ?_⟩
  rw [← ha]; rfl


theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc j).toOrderHom ∈ (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ k, k ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc j).toOrderHom) →
      k = j.castSucc ∨ k = j.succ := by
    rintro k ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin (n + 3), k ≠ i → (k : ℕ) = j ∨ (k : ℕ) = j + 1 := fun k hk => by
    rcases hr k (hne k hk) with h | h <;> simp [h]
  have hi0 : (0 : ℕ) < i := h0
  have hin : (i : ℕ) < n + 2 := hn
  rcases Nat.lt_or_ge (n + 3) 4 with h | h
  · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    simp at a b; omega
  · by_cases hi1 : (i : ℕ) = 1
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨3, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega

theorem innerFibrations_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E] (F : D ⥤ E) :
    innerFibrations (nerveMap F ≫ up (nerve E)) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling h0 hn σ
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk σ' hσ'.symm ?_)
  have : σ' ≫ nerveMap F = τ ≫ down _ := by
    refine nerve_simplex_ext _ (spine_mem_horn h0 hn) (vertex_mem_horn i 0) ?_
    rw [← Category.assoc, ← hσ', ← Category.assoc, ← sq.w, Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  rw [← Category.assoc, this, Category.assoc, down_up, Category.comp_id]

end Inner

section Sub
variable {D : Type} [Category.{0} D] {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex}
  (φ : (S : SSet.{0}) ⟶ nerve D)

def ss {e : ℕ} (g : ⦋e⦌ ⟶ ⦋d⦌) (h : stdSimplex.objMk g.toOrderHom ∈ S.obj (op ⦋e⦌)) :
    (S : SSet.{0}) _⦋e⦌ := ⟨_, h⟩

def sAr {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') : Arrow D :=
  Arrow.mk ((φ.app _ t).map (homOfLE h))

theorem sAr_eq_of {e e' : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (t' : (S : SSet.{0}) _⦋e'⦌)
    (k k' : Fin (e + 1)) (h : k ≤ k') (l l' : Fin (e' + 1)) (h' : l ≤ l')
    (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') : sAr φ t k k' h = sAr φ t' l l' h' := by
  have hm : ∀ {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k'),
      sAr φ ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t) 0 1 (Fin.zero_le _) =
        sAr φ t k k' h := fun t k k' h => by
    unfold sAr; rw [NatTrans.naturality_apply]; rfl
  have he : (S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (S : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [← hm t, ← hm t', he]

variable (hV : ∀ a : Fin (d + 1),
  stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋d⦌ a).toOrderHom ∈ S.obj (op ⦋0⦌))

def sV (a : Fin (d + 1)) : D := (φ.app _ (ss _ (hV a))).obj 0

theorem sObj_eq {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k : Fin (e + 1)) :
    (φ.app _ t).obj k = sV φ hV (t.1 k) :=
  congrArg Arrow.left (sAr_eq_of φ t (ss _ (hV (t.1 k))) k k le_rfl 0 0 le_rfl rfl rfl)

def sA (a b : Fin (d + 1)) (hab : a ≤ b)
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sV φ hV a ⟶ sV φ hV b :=
  eqToHom (sObj_eq φ hV (ss _ hm) 0).symm ≫ (φ.app _ (ss _ hm)).map (homOfLE (Fin.zero_le 1)) ≫
    eqToHom (sObj_eq φ hV (ss _ hm) 1)

theorem sAr_eq_A {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k')
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sAr φ t k k' h = Arrow.mk (sA φ hV (t.1 k) (t.1 k') _ hm) :=
  (sAr_eq_of φ t (ss _ hm) k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem sA_self (a : Fin (d + 1))
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sA φ hV a a le_rfl hm = 𝟙 _ :=
  arrow_eq ((sAr_eq_A φ hV (ss _ (hV a)) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((φ.app _ (ss _ (hV a))).map_id 0)))

theorem sA_comp (a b c : Fin (d + 1)) (hab : a ≤ b) (hbc : b ≤ c)
    (hT : stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
      S.obj (op ⦋2⦌)) (h₁ h₂ h₃) :
    sA φ hV a b hab h₁ ≫ sA φ hV b c hbc h₂ = sA φ hV a c (hab.trans hbc) h₃ := by
  let T := ss _ hT
  have h01 := sAr_eq_A φ hV T 0 1 (by decide) h₁
  have h12 := sAr_eq_A φ hV T 1 2 (by decide) h₂
  have h02 := sAr_eq_A φ hV T 0 2 (by decide) h₃
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((φ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem sA_congr {a a' b b' : Fin (d + 1)} (ha : a = a') (hb : b = b') (hab hm hab' hm') :
    Arrow.mk (sA φ hV a b hab hm) = Arrow.mk (sA φ hV a' b' hab' hm') := by
  subst ha hb; rfl

theorem mem_face {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') :
    stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌) := by
  convert ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t).2 using 1
  exact DFunLike.ext _ _ fun i => by fin_cases i <;> rfl

end Sub

section Realize
variable {D E : Type} [Category.{0} D] [Category.{0} E]

theorem composable_ext {m : ℕ} {F G : ComposableArrows D m}
    (h : ∀ a b (hab : a ≤ b), Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (G.map (homOfLE hab))) :
    F = G :=
  CategoryTheory.Functor.ext (fun a => congrArg Arrow.left (h a a le_rfl)) fun a b φ => by
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h a b (leOfHom φ))
    exact h'

theorem arrow_idx {m : ℕ} (F : ComposableArrows D m) {a a' b b' : Fin (m + 1)} (ha : a = a')
    (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    Arrow.mk (F.map (homOfLE h)) = Arrow.mk (F.map (homOfLE h')) := by
  subst ha hb; rfl

theorem arrow_comp_eqToHom {X Y Y' : D} (f : X ⟶ Y) (q : Y = Y') :
    Arrow.mk (f ≫ eqToHom q) = Arrow.mk f := by
  subst q; simp

theorem realize {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex} (φ : (S : SSet.{0}) ⟶ nerve D) (hV)
    (F : ComposableArrows D d)
    (hF : ∀ a b hab hm, Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (sA φ hV a b hab hm)) :
    S.ι ≫ SSet.yonedaEquiv.symm F = φ := by
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨e⟩ := m
  show (_ : ComposableArrows D e) = _
  exact composable_ext fun a b hab =>
    (hF _ _ _ (mem_face t a b hab)).trans (sAr_eq_A φ hV t a b hab _).symm

theorem realize_base (P : D ⥤ E) {m : ℕ} (F : ComposableArrows D m) (G : ComposableArrows E m)
    (h : ∀ a b (hab : a ≤ b),
      Arrow.mk (P.map (F.map (homOfLE hab))) = Arrow.mk (G.map (homOfLE hab))) :
    SSet.yonedaEquiv.symm F ≫ nerveMap P = SSet.yonedaEquiv.symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows E m) = _
  exact composable_ext h

theorem realize_delta {k : ℕ} (F : ComposableArrows D (k + 2)) (G : ComposableArrows D (k + 1))
    (h : ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (F.map (homOfLE
      (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (G.map (homOfLE hab))) :
    stdSimplex.δ (Fin.last (k + 2)) ≫ (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 2⦌)).symm F =
      (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 1⦌)).symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows D (k + 1)) = _
  exact composable_ext fun a b hab => (arrow_idx F (Fin.succAbove_last_apply a)
    (Fin.succAbove_last_apply b) _ _).trans (h a b hab)

end Realize

section RelLim
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

def IsRelProd {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i) : Prop :=
  ∀ (y : D) (β : P.obj y ⟶ P.obj x) (g : ∀ i, y ⟶ X i), (∀ i, P.map (g i) = β ≫ P.map (f i)) →
    ∃! h : y ⟶ x, P.map h = β ∧ ∀ i, h ≫ f i = g i

theorem mem_bd {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 1⦌) (j : Fin (k + 2)) (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (boundary.{0} (k + 1)).obj (op ⦋e⦌) :=
  (mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨l, hl⟩ => hj l hl⟩

theorem mem_hn {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 2⦌) (j : Fin (k + 3)) (hj0 : j ≠ Fin.last _)
    (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋e⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨j, hj0, fun ⟨l, hl⟩ => hj l hl⟩

theorem hVB (k : ℕ) (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋0⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp [Fin.ext_iff])
    · exact h0 h

theorem hVH (k : ℕ) (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ a).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp [Fin.ext_iff]) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp [Fin.ext_iff])
    · exact h0 h

theorem hmBself {k : ℕ} (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋1⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp [Fin.ext_iff])
      · exact h0 h

theorem hmHself {k : ℕ} (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp [Fin.ext_iff]) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp [Fin.ext_iff])
      · exact h0 h

theorem relLim_core {n k : ℕ} {x : D} {X : Fin n → D} {f : ∀ i, x ⟶ X i} (hf : IsRelProd P f)
    (ω₀ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve D)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve D))
    (G₀ : ComposableArrows E (k + 1)) (G : Fin n → ComposableArrows E (k + 2))
    (hx : sV ω₀ (hVB k) (Fin.last _) = x)
    (he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i))
    (hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc b.castSucc
      hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm))
    (hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)))
    (hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)))
    (hG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) =
      Arrow.mk (G₀.map (homOfLE hab))) :
    ∃ Ω : ComposableArrows D (k + 1),
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
        Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm)) ∧
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b),
        Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab))) ∧
      ∀ i, ∃ Sg : ComposableArrows D (k + 2),
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b) hm,
          Arrow.mk (Sg.map (homOfLE hab)) = Arrow.mk (sA (σ i) (hVH k) a b hab hm)) ∧
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b),
          Arrow.mk (P.map (Sg.map (homOfLE hab))) = Arrow.mk ((G i).map (homOfLE hab))) ∧
        ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (Sg.map (homOfLE
          (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (Ω.map (homOfLE hab)) := by
  set L := Fin.last (k + 1)
  set W := sV ω₀ (hVB k)
  have hL0 : L.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last _
  have h0L : (0 : Fin (k + 3)) ≠ L.castSucc := fun h => by simp [Fin.ext_iff, L] at h
  have h0l : (0 : Fin (k + 3)) ≠ Fin.last _ := fun h => by simp [Fin.ext_iff] at h
  have hmB : ∀ a b (hab : a ≤ b), b ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_bd _ L fun l => by
      fin_cases l
      · exact fun h => hb (le_antisymm (Fin.le_last _) (h ▸ hab))
      · exact hb
  have hmHl : ∀ a : Fin (k + 3), stdSimplex.objMk (SimplexCategory.mkOfLe a (Fin.last _)
      (Fin.le_last _)).toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a =>
    mem_hn _ (if a = L.castSucc then 0 else L.castSucc) (by split_ifs; exacts [h0l, hL0])
      fun l => by
        fin_cases l
        · change a ≠ _; split_ifs with h
          · exact fun h' => h0L (h'.symm.trans h)
          · exact fun h' => h h'
        · change Fin.last _ ≠ _; split_ifs; exacts [h0l.symm, hL0.symm]
  have hmH : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b < L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_hn _ L.castSucc hL0 fun l => by
      fin_cases l
      · exact (lt_of_le_of_lt hab hb).ne
      · exact hb.ne
  have hTB : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), c ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋2⦌) := fun a b c hab hbc hc =>
    mem_bd _ L fun l => by
      have hc' : c < L := Fin.lt_last_iff_ne_last.2 hc
      fin_cases l
      · exact (lt_of_le_of_lt (hab.trans hbc) hc').ne
      · exact (lt_of_le_of_lt hbc hc').ne
      · exact hc
  have hTH : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (k + 3)), j ≠ Fin.last _ → j ≠ a →
      j ≠ b → j ≠ c → stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋2⦌) := fun a b c hab hbc j hj ha hb hc =>
    mem_hn _ j hj fun l => by
      fin_cases l
      · exact ha.symm
      · exact hb.symm
      · exact hc.symm
  have hPV : ∀ a, P.obj (W a) = G₀.obj a := fun a =>
    congrArg Arrow.left (hB a a le_rfl (hmBself a))
  have hWH : ∀ i a, W a = sV (σ i) (hVH k) a.castSucc := fun i a =>
    (congrArg Arrow.left (hc i a a le_rfl (hmBself a) le_rfl (hmHself _))).symm
  have hXH : ∀ i, sV (σ i) (hVH k) (Fin.last _) = X i := fun i =>
    congrArg Arrow.right (he i (Fin.le_last _) (hmHl _))
  have hxH : ∀ i, sV (σ i) (hVH k) L.castSucc = x := fun i =>
    congrArg Arrow.left (he i (Fin.le_last _) (hmHl _))
  have hmHcs : ∀ (a b : Fin (k + 2)) (hab : a.castSucc ≤ b.castSucc) (j : Fin (k + 2)), j ≠ a →
      j ≠ b → stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab j ha hb =>
    mem_hn _ j.castSucc (Fin.castSucc_ne_last _) fun l => by
      fin_cases l
      · exact fun h => ha (Fin.castSucc_injective _ h).symm
      · exact fun h => hb (Fin.castSucc_injective _ h).symm
  have hlt : ∀ b : Fin (k + 3), b ≠ Fin.last _ → b ≠ L.castSucc → b < L.castSucc := by
    intro b h1 h2
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc, L] at h1 h2
    rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last, L]; omega
  have hne : ∀ a : Fin (k + 3), a ≤ L.castSucc → a ≠ Fin.last _ := fun a ha h =>
    hL0 (le_antisymm (Fin.le_last _) (h ▸ ha))
  let gg : ∀ a i, W a ⟶ X i := fun a i => eqToHom (hWH i a) ≫
    sA (σ i) (hVH k) a.castSucc (Fin.last _) (Fin.le_last _) (hmHl _) ≫ eqToHom (hXH i)
  let β : ∀ a, P.obj (W a) ⟶ P.obj x := fun a => eqToHom (hPV a) ≫
    G₀.map (homOfLE (Fin.le_last a)) ≫ eqToHom ((hPV L).symm.trans (congrArg P.obj hx))
  have hg : ∀ a i, P.map (gg a i) = β a ≫ P.map (f i) := fun a i => by
    refine arrow_eq ((arrow_map P (arrow_conj _ _ _)).trans ((hH i _ _ _ _).trans ?_))
    refine Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_comp
      ((G i).map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))))
      ((G i).map (homOfLE (Fin.le_last L.castSucc))) _ _
      ((hG i a L (Fin.le_last a) _).trans (arrow_conj _ _ _).symm)
      ((hH i _ _ (Fin.le_last _) (hmHl _)).symm.trans (arrow_map P (he i _ _))))
  choose hA hAspec using fun a => hf (W a) (β a) (fun i => gg a i) (hg a)
  have K2 : ∀ a hm, hA a = sA ω₀ (hVB k) a L (Fin.le_last a) hm ≫ eqToHom hx := fun a hm => by
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hm
    have hja : j ≠ a := fun h => hj ⟨0, h.symm⟩
    have hjL : j ≠ L := fun h => hj ⟨1, h.symm⟩
    refine ((hAspec a).2 _ ⟨?_, fun i => ?_⟩).symm
    · exact arrow_eq ((arrow_map P (arrow_comp_eqToHom _ _)).trans
        ((hB _ _ _ _).trans (arrow_conj _ _ _).symm))
    · refine arrow_eq ((arrow_comp _ _ _ _ ((arrow_comp_eqToHom _ _).trans
        (hc i a L _ hm (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))
          (hmHcs _ _ _ j hja hjL)).symm) (he i (Fin.le_last _) (hmHl _)).symm).trans ?_)
      refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ j.castSucc
        (Fin.castSucc_ne_last _) (fun h => hja (Fin.castSucc_injective _ h))
        (fun h => hjL (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)) _ _
        (hmHl _))).trans ?_
      exact (arrow_conj _ _ _).symm
  let Ωm : ∀ a b : Fin (k + 2), a ≤ b → (W a ⟶ W b) := fun a b hab =>
    if hb : b = L then hA a ≫ eqToHom (hx.symm.trans (congrArg W hb.symm))
    else sA ω₀ (hVB k) a b hab (hmB a b hab hb)
  have ΩmL : ∀ a hab, Arrow.mk (Ωm a L hab) = Arrow.mk (hA a) := fun a hab => by
    simp only [Ωm]; rw [dif_pos trivial]; exact arrow_comp_eqToHom _ _
  have ΩmB : ∀ a b hab (hb : b ≠ L), Ωm a b hab = sA ω₀ (hVB k) a b hab (hmB a b hab hb) :=
    fun a b hab hb => by simp only [Ωm]; rw [dif_neg hb]
  have Ω_id : ∀ a, Ωm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = L
    · subst ha
      exact arrow_eq ((ΩmL _ _).trans ((congrArg Arrow.mk (K2 _ (hmBself _))).trans
        ((arrow_comp_eqToHom _ _).trans (congrArg Arrow.mk (sA_self _ _ _ _)))))
    · rw [ΩmB a a le_rfl ha]; exact sA_self _ _ _ _
  have Ω_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Ωm a c (hab.trans hbc) = Ωm a b hab ≫ Ωm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = L
    · subst hc'
      by_cases hb : b = L
      · subst hb; rw [Ω_id, Category.comp_id]
      · have haL : a.castSucc ≠ L.castSucc := fun h =>
          hb (le_antisymm (Fin.le_last _) ((Fin.castSucc_injective _ h) ▸ hab))
        have key : sA ω₀ (hVB k) a b hab (hmB a b hab hb) ≫ hA b = hA a := by
          refine (hAspec a).2 _ ⟨?_, fun i => ?_⟩
          · rw [P.map_comp, (hAspec b).1.1]
            refine arrow_eq ((arrow_comp _ _ _ _ (hB _ _ _ _) (arrow_conj _ _ _)).trans ?_)
            exact (Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_conj _ _ _).symm)
          · rw [Category.assoc, (hAspec b).1.2 i]
            refine arrow_eq ((arrow_comp _ _ _ _ (hc i a b hab _
              (Fin.castSucc_le_castSucc_iff.2 hab) (hmHcs _ _ _ L (Ne.symm (fun h =>
                haL (congrArg Fin.castSucc h))) (Ne.symm hb))).symm (arrow_conj _ _ _)).trans ?_)
            refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ L.castSucc hL0
              (Ne.symm haL) (fun h => hb (Fin.castSucc_injective _ h).symm) hL0) _ _
              (hmHl _))).trans ?_
            exact (arrow_conj _ _ _).symm
        simp only [Ωm]; rw [dif_pos trivial, dif_pos trivial, dif_neg hb, ← key, Category.assoc]
    · have hb : b ≠ L := (lt_of_le_of_lt hbc (Fin.lt_last_iff_ne_last.2 hc')).ne
      rw [ΩmB a c _ hc', ΩmB a b hab hb, ΩmB b c hbc hc']
      exact (sA_comp _ _ _ _ _ hab hbc (hTB a b c hab hbc hc') _ _ _).symm
  let Ω : ComposableArrows D (k + 1) :=
    { obj := W
      map := fun {a b} φ => Ωm a b (leOfHom φ)
      map_id := Ω_id
      map_comp := fun {a b c} φ ψ => Ω_comp a b c (leOfHom φ) (leOfHom ψ) }
  have Ω1 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
      Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro a b hab hm
    change Arrow.mk (Ωm a b hab) = _
    by_cases hb : b = L
    · subst hb
      exact (ΩmL _ _).trans ((congrArg Arrow.mk (K2 a hm)).trans (arrow_comp_eqToHom _ _))
    · rw [ΩmB a b hab hb]
  have Ω2 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b),
      Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro a b hab
    change Arrow.mk (P.map (Ωm a b hab)) = _
    by_cases hb : b = L
    · subst hb
      exact (arrow_map P (ΩmL _ _)).trans ((congrArg Arrow.mk (hAspec a).1.1).trans
        (arrow_conj _ _ _))
    · rw [ΩmB a b hab hb]; exact hB _ _ _ _
  refine ⟨Ω, Ω1, Ω2, fun i => ?_⟩
  let V := sV (σ i) (hVH k)
  have memS : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b ≠ L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb => by
    by_cases hbl : b = Fin.last _
    · subst hbl; exact hmHl a
    · exact hmH a b hab (hlt b hbl hb)
  let Sm : ∀ a b : Fin (k + 3), a ≤ b → (V a ⟶ V b) := fun a b hab =>
    if hb : b = L.castSucc then
      eqToHom ((congrArg V (Fin.castSucc_castPred a (hne a (hb ▸ hab)))).symm.trans
        (hWH i _).symm) ≫ hA (a.castPred (hne a (hb ▸ hab))) ≫
          eqToHom ((hxH i).symm.trans (congrArg V hb.symm))
    else sA (σ i) (hVH k) a b hab (memS a b hab hb)
  have SmL : ∀ a hab, Arrow.mk (Sm a L.castSucc hab) = Arrow.mk (hA (a.castPred (hne a hab))) :=
    fun a hab => by simp only [Sm]; rw [dif_pos trivial]; exact arrow_conj _ _ _
  have SmB : ∀ a b hab (hb : b ≠ L.castSucc),
      Sm a b hab = sA (σ i) (hVH k) a b hab (memS a b hab hb) :=
    fun a b hab hb => by simp only [Sm]; rw [dif_neg hb]
  have hv' : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk (Sm a.castSucc b.castSucc hab') = Arrow.mk (Ωm a b hab) := by
    intro a b hab hab'
    by_cases hb : b = L
    · subst hb
      refine (SmL _ _).trans (Eq.trans ?_ (ΩmL a hab).symm)
      rw [Fin.castPred_castSucc]
    · rw [SmB _ _ _ (fun h => hb (Fin.castSucc_injective _ h)), ΩmB a b hab hb]
      exact hc i a b hab _ hab' _
  have Sm_id : ∀ a, Sm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = Fin.last _
    · rw [SmB a a le_rfl (fun h => hL0 (h.symm.trans ha))]; exact sA_self _ _ _ _
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
      exact arrow_eq ((hv' a' a' le_rfl le_rfl).trans ((congrArg Arrow.mk (Ω_id a')).trans
        (congrArg (fun Z => Arrow.mk (𝟙 Z)) (hWH i a'))))
  have Sm_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Sm a c (hab.trans hbc) = Sm a b hab ≫ Sm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = Fin.last _
    · subst hc'
      by_cases hb : b = Fin.last _
      · subst hb; rw [Sm_id, Category.comp_id]
      · rw [SmB a _ _ hL0.symm, SmB b _ hbc hL0.symm]
        by_cases hb' : b = L.castSucc
        · subst hb'
          refine arrow_eq (Eq.symm ?_)
          refine (arrow_comp _ _ _ _ (SmL a hab) (he i _ _)).trans ?_
          refine (congrArg Arrow.mk ((hAspec _).1.2 i)).trans ((arrow_conj _ _ _).trans ?_)
          exact sA_congr _ _ (Fin.castSucc_castPred _ _) rfl _ _ _ _
        · have hbl := hlt b hb hb'
          rw [SmB a b hab hb']
          exact (sA_comp _ _ _ _ _ hab hbc (hTH _ _ _ _ _ L.castSucc hL0
            (lt_of_le_of_lt hab hbl).ne' hbl.ne' hL0) _ _ _).symm
    · obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hc'
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : b = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hbc)))
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : a = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hab.trans hbc)))
      have hab₀ := Fin.castSucc_le_castSucc_iff.1 hab
      have hbc₀ := Fin.castSucc_le_castSucc_iff.1 hbc
      refine arrow_eq ((hv' a' c' (hab₀.trans hbc₀) _).trans ?_)
      rw [Ω_comp a' b' c' hab₀ hbc₀]
      exact arrow_comp _ _ _ _ (hv' a' b' hab₀ hab).symm (hv' b' c' hbc₀ hbc).symm
  let Sg : ComposableArrows D (k + 2) :=
    { obj := V
      map := fun {a b} φ => Sm a b (leOfHom φ)
      map_id := Sm_id
      map_comp := fun {a b c} φ ψ => Sm_comp a b c (leOfHom φ) (leOfHom ψ) }
  refine ⟨Sg, fun a b hab hm => ?_, fun a b hab => ?_, fun a b hab => hv' a b hab _⟩
  · change Arrow.mk (Sm a b hab) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 hm
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj0
      have hm' := mem_bd (SimplexCategory.mkOfLe a' L (Fin.le_last a')) j' fun l => by
        fin_cases l
        · exact fun h => hj ⟨0, congrArg Fin.castSucc h⟩
        · exact fun h => hj ⟨1, congrArg Fin.castSucc h⟩
      exact (hv' a' L (Fin.le_last a') hab).trans ((Ω1 a' L _ hm').trans
        (hc i a' L _ hm' _ hm).symm)
    · rw [SmB a b hab hb]
  · change Arrow.mk (P.map (Sm a b hab)) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      exact (arrow_map P (hv' a' L (Fin.le_last a') hab)).trans ((Ω2 a' L (Fin.le_last a')).trans
        (hG i a' L (Fin.le_last a') hab).symm)
    · rw [SmB a b hab hb]; exact hH _ _ _ _ _

theorem up_cancel {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f ≫ up Y = g ≫ up Y) : f = g := by
  have := congrArg (· ≫ down Y) h
  simpa only [Category.assoc, up_down, Category.comp_id] using this

set_option maxHeartbeats 1000000 in
theorem isDiscreteRelativeLimit_nerve {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i)
    (hf : IsRelProd P f) :
    IsDiscreteRelativeLimit (nerveMap P ≫ up (nerve E)) (ComposableArrows.mk₀ x)
      (fun i => ComposableArrows.mk₁ (f i)) := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨G₀, rfl⟩ : ∃ G₀, SSet.yonedaEquiv.symm G₀ ≫ up (nerve E) = τ₀ :=
    ⟨SSet.yonedaEquiv (τ₀ ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩
  choose G hG using fun i => (⟨SSet.yonedaEquiv (τ i ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩ :
    ∃ G, SSet.yonedaEquiv.symm G ≫ up (nerve E) = τ i)
  obtain rfl : τ = fun i => SSet.yonedaEquiv.symm (G i) ≫ up (nerve E) :=
    funext fun i => (hG i).symm
  have hτ₀' : ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm G₀ = ω₀ ≫ nerveMap P :=
    up_cancel (by simpa only [Category.assoc] using hτ₀)
  have hτ' : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ SSet.yonedaEquiv.symm (G i) =
      σ i ≫ nerveMap P := fun i => up_cancel (by simpa only [Category.assoc] using hτ i)
  have hττ' : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ SSet.yonedaEquiv.symm (G i) =
      SSet.yonedaEquiv.symm G₀ := fun i => up_cancel (by simpa only [Category.assoc] using hττ i)
  have hx : sV ω₀ (hVB k) (Fin.last _) = x :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) (hω _
      (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; rfl)))
  have he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i) := fun i hle hm => by
    have hq : (σ i).app _ (ss _ hm) = ComposableArrows.mk₁ (f i) := by
      refine Eq.trans ?_ (hσe i)
      congr 1
      exact Subtype.ext (DFunLike.ext _ _ fun l => by fin_cases l <;> rfl)
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm.trans
      (congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1)))) hq)
  have hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc
      b.castSucc hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro i a b hab hm hab' hm'
    have ht : (stdSimplex.δ (Fin.last (k + 2))).app _ (ss _ hm).1 =
        stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab').toOrderHom :=
      DFunLike.ext _ _ fun l => by fin_cases l <;> exact Fin.succAbove_last_apply _
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm') 0 1 (Fin.zero_le 1) hm').symm.trans
      ((congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1))))
        (hσω i _ (ss _ hm) (ss _ hm') ht.symm)).trans
          (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm))
  have hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)) := fun a b hab hm =>
    (arrow_map P (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1)))) hτ₀'.symm)
  have hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)) := fun i a b hab hm =>
    (arrow_map P (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1))))
          (hτ' i).symm)
  have hGG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro i a b hab hab'
    have h := congrArg SSet.yonedaEquiv (hττ' i)
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact (arrow_idx (G i) (Fin.succAbove_last_apply a).symm (Fin.succAbove_last_apply b).symm
      hab' _).trans (congrArg (fun z : ComposableArrows E (k + 1) =>
        Arrow.mk (z.map (homOfLE hab))) h)
  obtain ⟨Ω, hΩ1, hΩ2, hS⟩ := relLim_core P hf ω₀ σ G₀ G hx he hc hB hH hGG
  refine ⟨SSet.yonedaEquiv.symm Ω, realize ω₀ (hVB k) Ω hΩ1,
    by rw [← Category.assoc, realize_base P Ω G₀ hΩ2], fun i => ?_⟩
  obtain ⟨Sg, h1, h2, h3⟩ := hS i
  exact ⟨SSet.yonedaEquiv.symm Sg, realize (σ i) (hVH k) Sg h1,
    by rw [← Category.assoc, realize_base P Sg (G i) h2], realize_delta Sg Ω h3⟩

end RelLim

section NatModel


def push {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℕ) (j : Fin Y) : ℕ :=
  ∑ i : Fin X, if f.hom.toFun (some i) = some j then a i else 0

theorem push_id (X : FinPointed) (a : Fin X → ℕ) : push (𝟙 X) a = a := by
  funext j
  simp [push]

theorem push_comp {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ) :
    push (f ≫ g) a = push g (push f a) := by
  funext l
  have hn : g.hom.toFun none = none := g.hom.map_point
  simp only [push]
  have : ∀ k : Fin Y, (if g.hom.toFun (some k) = some l then
      ∑ i, (if f.hom.toFun (some i) = some k then a i else 0) else 0) =
      ∑ i, if g.hom.toFun (some k) = some l ∧ f.hom.toFun (some i) = some k then a i else 0 := by
    intro k
    split_ifs with h
    · exact Finset.sum_congr rfl fun i _ => by simp [h]
    · exact (Finset.sum_eq_zero fun i _ => by simp [h]).symm
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some l then a i else 0) = _
  cases h : f.hom.toFun (some i) with
  | none => simp [hn]
  | some k0 =>
    rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp

theorem push_proj (n : ℕ) (i : Fin n) (a : Fin n → ℕ) :
    push (FinPointed.proj n i) a = fun _ => a i := by
  funext j
  rw [Subsingleton.elim j 0]
  simp only [push]
  rw [Finset.sum_eq_single i (fun k _ hk => by
    change (if (if k = i then some (0 : Fin 1) else none) = some 0 then a k else 0) = 0
    simp [hk]) (by simp)]
  change (if (if i = i then some (0 : Fin 1) else none) = some 0 then a i else 0) = a i
  simp

def natGamma : FinPointed ⥤ Type where
  obj X := Fin X → ℕ
  map f := TypeCat.ofHom (push f)
  map_id X := by ext a; exact congrFun (push_id X a) _
  map_comp f g := by ext a; exact congrFun (push_comp f g a) _

abbrev natOpProj : nerve natGamma.Elements ⟶ finPointedNerve.{0} :=
  nerveMap (CategoryOfElements.π natGamma) ≫ up (nerve FinPointed)

def unitObj (a : ℕ) : natGamma.Elements := ⟨FinPointed.of 1, fun _ => a⟩

def total (e : natGamma.Elements) : ℕ := ∑ i, e.2 i

theorem eq_unitObj (e : natGamma.Elements) (h : e.1 = FinPointed.of 1) :
    e = unitObj (total e) := by
  obtain ⟨X, a⟩ := e
  change X = (1 : ℕ) at h
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  fin_cases i
  exact (Fin.sum_univ_one (a : Fin 1 → ℕ)).symm

def natLeg (x : natGamma.Elements) (i : Fin x.1) : x ⟶ unitObj (x.2 i) :=
  ⟨FinPointed.proj x.1 i, push_proj x.1 i x.2⟩

theorem isStrongCocart_elem {x y : natGamma.Elements} (f : x ⟶ y) :
    IsStrongCocart (CategoryOfElements.π natGamma) f := by
  intro z g β hβ
  have hβ' : f.1 ≫ β = g.1 := hβ
  have hf : push f.1 x.2 = y.2 := f.2
  have hg : push g.1 x.2 = z.2 := g.2
  have hz : push β y.2 = z.2 := (congrArg (push β) hf).symm.trans ((push_comp f.1 β x.2).symm.trans
    ((congrArg (fun φ => push φ x.2) hβ').trans hg))
  refine ⟨⟨β, hz⟩, ⟨Subtype.ext hβ', rfl⟩, ?_⟩
  rintro h ⟨-, hP⟩
  exact Subtype.ext hP

theorem natRelProd (x : natGamma.Elements) :
    IsRelProd (CategoryOfElements.π natGamma) (natLeg x) := by
  intro y β g hg
  have hg' : ∀ i, (g i).1 = β ≫ FinPointed.proj x.1 i := hg
  have key : push β y.2 = x.2 := funext fun i => by
    have h2 : push (g i).1 y.2 = fun _ => x.2 i := (g i).2
    have h3 : push (FinPointed.proj x.1 i) (push β y.2) = fun _ => x.2 i :=
      (push_comp β _ y.2).symm.trans ((congrArg (fun φ => push φ y.2) (hg' i)).symm.trans h2)
    exact (congrFun (push_proj x.1 i (push β y.2)) 0).symm.trans (congrFun h3 0)
  refine ⟨⟨β, key⟩, ⟨rfl, fun i => Subtype.ext (hg' i).symm⟩, ?_⟩
  rintro h ⟨hP, -⟩
  exact Subtype.ext hP

theorem natOpProj_mk₁ {x y : natGamma.Elements} (f : x ⟶ y) :
    natOpProj.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve natGamma.Elements) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ f.1) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

theorem isCocartesianEdge_natOp (e : (nerve natGamma.Elements) _⦋1⦌) :
    IsCocartesianEdge natOpProj e := by
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (isStrongCocart_elem φ))

theorem isCocartesianFibration_natOp : IsCocartesianFibration natOpProj := by
  refine ⟨innerFibrations_nerveMap _, fun x g hg => ?_⟩
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hb : b = a.1 := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  subst hb
  let ψ : a ⟶ ⟨c, natGamma.map φ a.2⟩ := ⟨φ, rfl⟩
  exact ⟨ComposableArrows.mk₁ ψ, ComposableArrows.ext₀ rfl, natOpProj_mk₁ ψ,
    isCocartesianEdge_natOp _⟩

theorem isInfinityOperad_natOp : IsInfinityOperad natOpProj := by
  refine ⟨innerFibrations_nerveMap _, fun x g _ hx =>
    isCocartesianFibration_natOp.2 x g hx, ?_, ?_⟩
  · intro m x e hx he
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
    have ha : a.1 = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst ha
    have he' : e = fun i => ComposableArrows.mk₁ (natLeg a i) :=
      funext fun i => by
        obtain ⟨h1, h2, -⟩ := he i
        obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i)
        rw [hφ] at h1 h2 ⊢
        have hb : b = a := congrArg (fun z : ComposableArrows natGamma.Elements 0 => z.obj 0) h1
        subst hb
        obtain ⟨c1, c2⟩ := c
        have hc1 : c1 = FinPointed.of 1 :=
          congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h2
        subst hc1
        replace h2 := (natOpProj_mk₁ φ).symm.trans h2
        have hφ' : φ.1 = FinPointed.proj b.1 i :=
          arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h2)
        have hc2 : c2 = fun _ => b.2 i := by
          have h3 : push φ.1 b.2 = c2 := φ.2
          exact (h3.symm.trans (congrArg (fun φ => push φ b.2) hφ')).trans (push_proj b.1 i b.2)
        subst hc2
        exact congrArg ComposableArrows.mk₁ (Subtype.ext hφ')
    rw [he']
    exact isDiscreteRelativeLimit_nerve _ _ (natRelProd a)
  · intro m c hc
    let x : natGamma.Elements := ⟨FinPointed.of m, fun i => total ((c i).obj 0)⟩
    refine ⟨ComposableArrows.mk₀ x, fun i => ComposableArrows.mk₁ (natLeg x i), rfl,
      fun i => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ ?_, natOpProj_mk₁ _,
        isCocartesianEdge_natOp _⟩⟩
    exact (eq_unitObj _
      (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i))).symm

theorem isOMonoidal_natOp : IsOMonoidal (𝟙 finPointedNerve.{0}) natOpProj :=
  ⟨isInfinityOperad_comm, isCocartesianFibration_natOp,
    by simpa using isInfinityOperad_natOp,
    fun _ he => ⟨he.1, isCocartesianEdge_id' _⟩⟩

end NatModel

end NatModel


section TerminalNorm

open MonoidalClosed

variable {S X Z : SSet.{u}}

theorem toHom_eq_of_id {f : X ⟶ S} (v : (relativeFunctorSpace f (𝟙 S)) _⦋0⦌) :
    relativeFunctorSpace.toHom v = f := by
  have h := uncurry_fiber_comp (q := 𝟙 S) (fB := f) (yonedaEquiv.symm v)
  rw [Category.comp_id] at h
  unfold relativeFunctorSpace.toHom homOfVertex
  rw [← yonedaEquiv_symm_comp, h]
  simp

theorem hom_ext_fun_id {f : X ⟶ S} (a b : Z ⟶ relativeFunctorSpace f (𝟙 S)) : a = b := by
  rw [← cancel_mono (pullback.snd ((ihom X).map (𝟙 S)) _)]
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem hom_ext_alg_id {f : X ⟶ S} {IX : X _⦋1⦌ → Prop} {IS : S _⦋1⦌ → Prop}
    (a b : Z ⟶ (edgePreservingFunctors f (𝟙 S) IX IS : SSet.{u})) : a = b := by
  rw [← cancel_mono (Subcomplex.ι _)]
  exact hom_ext_fun_id _ _

def toAlgId (f : X ⟶ S) (IX : X _⦋1⦌ → Prop) (IS : S _⦋1⦌ → Prop)
    (hf : ∀ e, IX e → IS (f.app _ e)) (Z : SSet.{u}) :
    Z ⟶ (edgePreservingFunctors f (𝟙 S) IX IS : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.isTerminalObj₀.from Z ≫
      inv (pullback.snd ((ihom X).map (𝟙 S)) _)) (by
    rintro m _ ⟨x, rfl⟩
    refine InfinityOperad.Aux.mem_largestWith_of_forall fun g e he => ?_
    rw [toHom_eq_of_id]
    exact hf e he)

theorem isNorm_terminal {O C : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}
    (hp : IsOMonoidal pO p) (hC : ∀ e : C _⦋1⦌, IsCocartesianEdge (p ≫ pO) e) :
    IsNorm pO p (𝟙 C) (𝟙 O) (pullback.snd (𝟙 O) p) where
  monoidal := hp
  isofibration := ⟨FunctionOperadSanity.isIsofibration_of_isIso _,
    FunctionOperadSanity.isIsofibration_of_isIso _⟩
  operad := ⟨by simpa only [Category.id_comp] using hp.totalOperad,
    by simpa only [Category.id_comp] using hp.operad⟩
  inert := ⟨fun e he => by simpa only [Category.id_comp, NatTrans.id_app, id_apply] using he,
    fun e he => by simpa only [Category.id_comp, NatTrans.id_app, id_apply] using he⟩
  over := Category.comp_id _
  universal O'' pO'' g _ hg := by
    intro A B
    have hA : ∀ e, IsInertOver pO'' e → IsInertOver (𝟙 O ≫ pO) (g.app _ e) := fun e he => by
      rw [Category.id_comp]
      exact hg.2 e he
    have hB : ∀ e, IsInertOver (pullback.snd g p ≫ p ≫ pO) e →
        IsInertOver (𝟙 C ≫ p ≫ pO) ((pullback.snd g p).app _ e) := fun e he => by
      rw [Category.id_comp]
      exact ⟨he.1, hC _⟩
    let θ : (A : SSet.{u}) ⟶ B := toAlgId _ _ _ hB A
    let θ' : (B : SSet.{u}) ⟶ A := toAlgId _ _ _ hA B
    have hΨ : (pullback.fst g p ▷ _) ≫
        (O'' ◁ (A.ι ≫ pullback.fst ((ihom O'').map (𝟙 O)) _)) ≫ (ihom.ev O'').app O =
        (pullback.fst g p ▷ _) ≫ uncurry (A.ι ≫ pullback.fst ((ihom O'').map (𝟙 O)) _) := by
      rw [uncurry_eq]
    refine ⟨θ, ⟨pullback.lift _ (fst _ _ ≫ pullback.snd g p) ?_, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _, ?_⟩, ?_⟩
    · rw [hΨ, Category.comp_id, Category.assoc,
        ← Category.comp_id (uncurry (A.ι ≫ pullback.fst ((ihom O'').map (𝟙 O)) _)),
        uncurry_fiber_comp, whiskerRight_fst_assoc, pullback.condition]
    · rw [pullback.lift_snd, ← Category.comp_id (uncurry _), ← Category.assoc θ,
        uncurry_fiber_comp]
    · let e : (A : SSet.{u}) ≅ B :=
        { hom := θ
          inv := θ'
          hom_inv_id := hom_ext_alg_id _ _
          inv_hom_id := hom_ext_alg_id _ _ }
      exact isCategoricalEquivalence_of_iso e

theorem isNorm_natOp :
    IsNorm (𝟙 finPointedNerve.{0}) NatModel.natOpProj (𝟙 _) (𝟙 finPointedNerve.{0})
      (pullback.snd (𝟙 finPointedNerve.{0}) NatModel.natOpProj) :=
  isNorm_terminal NatModel.isOMonoidal_natOp fun e => by
    simpa only [Category.comp_id] using NatModel.isCocartesianEdge_natOp e

end TerminalNorm


namespace PicModel

open NatModel MonoidalClosed

def zpush {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℤ) (j : Fin Y) : ℤ :=
  ∑ i : Fin X, if f.hom.toFun (some i) = some j then a i else 0

theorem zpush_id (X : FinPointed) (a : Fin X → ℤ) : zpush (𝟙 X) a = a := by
  funext j
  simp [zpush]

theorem zpush_comp {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℤ) :
    zpush (f ≫ g) a = zpush g (zpush f a) := by
  funext l
  have hn : g.hom.toFun none = none := g.hom.map_point
  simp only [zpush]
  have : ∀ k : Fin Y, (if g.hom.toFun (some k) = some l then
      ∑ i, (if f.hom.toFun (some i) = some k then a i else 0) else 0) =
      ∑ i, if g.hom.toFun (some k) = some l ∧ f.hom.toFun (some i) = some k then a i else 0 := by
    intro k
    split_ifs with h
    · exact Finset.sum_congr rfl fun i _ => by simp [h]
    · exact (Finset.sum_eq_zero fun i _ => by simp [h]).symm
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some l then a i else 0) = _
  cases h : f.hom.toFun (some i) with
  | none => simp [hn]
  | some k0 =>
    rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp

theorem zpush_add {X Y : FinPointed} (f : X ⟶ Y) (a b : Fin X → ℤ) :
    zpush f (a + b) = zpush f a + zpush f b := by
  funext j
  simp only [zpush, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem zpush_zero {X Y : FinPointed} (f : X ⟶ Y) : zpush f 0 = 0 := by
  funext j
  simp [zpush]

theorem zpush_proj (n : ℕ) (i : Fin n) (a : Fin n → ℤ) :
    zpush (FinPointed.proj n i) a = fun _ => a i := by
  funext j
  rw [Subsingleton.elim j 0]
  simp only [zpush]
  rw [Finset.sum_eq_single i (fun k _ hk => by
    change (if (if k = i then some (0 : Fin 1) else none) = some 0 then a k else 0) = 0
    simp [hk]) (by simp)]
  change (if (if i = i then some (0 : Fin 1) else none) = some 0 then a i else 0) = a i
  simp

structure PicOp where
  pt : FinPointed

instance : Category.{0} PicOp where
  Hom X Y := (X.pt ⟶ Y.pt) × (Fin Y.pt → ℤ)
  id X := (𝟙 X.pt, 0)
  comp f g := (f.1 ≫ g.1, zpush g.1 f.2 + g.2)
  id_comp f := Prod.ext (Category.id_comp _) (by
    show zpush f.1 0 + f.2 = f.2
    rw [zpush_zero, zero_add])
  comp_id f := Prod.ext (Category.comp_id _) (by
    show zpush (𝟙 _) f.2 + 0 = f.2
    rw [zpush_id, add_zero])
  assoc f g h := Prod.ext (Category.assoc _ _ _) (by
    show zpush h.1 (zpush g.1 f.2 + g.2) + h.2 = zpush (g.1 ≫ h.1) f.2 + (zpush h.1 g.2 + h.2)
    rw [zpush_add, zpush_comp, add_assoc])

theorem pic_comp_fst {X Y Z : PicOp} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

theorem pic_comp_snd {X Y Z : PicOp} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).2 = zpush g.1 f.2 + g.2 := rfl

def picπ : PicOp ⥤ FinPointed where
  obj X := X.pt
  map f := f.1

def picS : FinPointed ⥤ PicOp where
  obj X := ⟨X⟩
  map f := (f, 0)
  map_comp f g := Prod.ext rfl (by
    show (0 : Fin _ → ℤ) = zpush g 0 + 0
    rw [zpush_zero, add_zero])

structure FunOp where
  el : natGamma.Elements

instance : Category.{0} FunOp where
  Hom x y := (x.el ⟶ y.el) × (Fin y.el.1 → ℤ)
  id x := (𝟙 x.el, 0)
  comp f g := (f.1 ≫ g.1, zpush g.1.1 f.2 + g.2)
  id_comp f := Prod.ext (Category.id_comp _) (by
    show zpush f.1.1 0 + f.2 = f.2
    rw [zpush_zero, zero_add])
  comp_id f := Prod.ext (Category.comp_id _) (by
    show zpush (𝟙 _) f.2 + 0 = f.2
    rw [zpush_id, add_zero])
  assoc f g h := Prod.ext (Category.assoc _ _ _) (by
    show zpush h.1.1 (zpush g.1.1 f.2 + g.2) + h.2 =
      zpush (g.1.1 ≫ h.1.1) f.2 + (zpush h.1.1 g.2 + h.2)
    rw [zpush_add, zpush_comp, add_assoc])

theorem fun_comp_fst {x y z : FunOp} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

theorem fun_comp_snd {x y z : FunOp} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).2 = zpush g.1.1 f.2 + g.2 := rfl

def funP1 : FunOp ⥤ natGamma.Elements where
  obj x := x.el
  map f := f.1

def funP2 : FunOp ⥤ PicOp where
  obj x := ⟨x.el.1⟩
  map f := (f.1.1, f.2)

abbrev pC : nerve PicOp ⟶ finPointedNerve.{0} := nerveMap picπ ≫ up (nerve FinPointed)

abbrev qT : nerve FunOp ⟶ nerve PicOp := nerveMap funP2

abbrev p1 : nerve FunOp ⟶ nerve natGamma.Elements := nerveMap funP1

def secS : finPointedNerve.{0} ⟶ nerve PicOp := down (nerve FinPointed) ≫ nerveMap picS

theorem qE_pC : qT ≫ pC = nerveMap (funP2 ⋙ picπ) ≫ up (nerve FinPointed) := rfl

theorem p1_natOpProj : p1 ≫ natOpProj = qT ≫ pC := rfl

theorem secS_pC : secS ≫ pC = 𝟙 _ := rfl

theorem pmk₁ {D : Type} [Category.{0} D] (P : D ⥤ FinPointed) {x y : D} (f : x ⟶ y) :
    (nerveMap P ≫ up (nerve FinPointed)).app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ (P.map f)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

theorem nerveMap_mk₁ {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) =
      ComposableArrows.mk₁ (P.map f) :=
  nerveMap_app_mk₁ P f

theorem isStrongCocart_pic {x y : PicOp} (f : x ⟶ y) : IsStrongCocart picπ f := by
  intro z g β₀ hβ
  let β : y.pt ⟶ z.pt := β₀
  have hβ' : f.1 ≫ β = g.1 := hβ
  refine ⟨(β, g.2 - zpush β f.2), ⟨Prod.ext hβ' (by
    show zpush β f.2 + (g.2 - zpush β f.2) = g.2
    abel), rfl⟩, ?_⟩
  rintro h ⟨h1, h2⟩
  have h2' : h.1 = β := h2
  refine Prod.ext h2' ?_
  have h3 : zpush h.1 f.2 + h.2 = g.2 := congrArg Prod.snd h1
  rw [h2'] at h3
  show h.2 = g.2 - zpush β f.2
  rw [← h3]
  abel

theorem isStrongCocart_fun {x y : FunOp} (f : x ⟶ y) : IsStrongCocart (funP2 ⋙ picπ) f := by
  intro z g β₀ hβ
  let β : y.el.1 ⟶ z.el.1 := β₀
  obtain ⟨h0, ⟨h0c, h0p⟩, h0u⟩ := isStrongCocart_elem f.1 g.1 β hβ
  have h0p' : h0.1 = β := h0p
  refine ⟨(h0, g.2 - zpush β f.2), ⟨Prod.ext h0c (by
    show zpush h0.1 f.2 + (g.2 - zpush β f.2) = g.2
    rw [h0p']
    abel), h0p⟩, ?_⟩
  rintro h ⟨h1, h2⟩
  have h2' : h.1.1 = β := h2
  have e1 : h.1 = h0 := h0u h.1 ⟨congrArg Prod.fst h1, h2⟩
  refine Prod.ext e1 ?_
  have h3 : zpush h.1.1 f.2 + h.2 = g.2 := congrArg Prod.snd h1
  rw [h2'] at h3
  show h.2 = g.2 - zpush β f.2
  rw [← h3]
  abel

theorem isCocartesianEdge_pC (e : (nerve PicOp) _⦋1⦌) : IsCocartesianEdge pC e := by
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (isStrongCocart_pic φ))

theorem isCocartesianEdge_fun (e : (nerve FunOp) _⦋1⦌) : IsCocartesianEdge (qT ≫ pC) e := by
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (isStrongCocart_fun φ))

def picLeg (m : ℕ) (i : Fin m) (t : Fin 1 → ℤ) :
    (⟨FinPointed.of m⟩ : PicOp) ⟶ ⟨FinPointed.of 1⟩ :=
  (FinPointed.proj m i, t)

theorem picRelProd (m : ℕ) (t : Fin m → Fin 1 → ℤ) :
    IsRelProd picπ (fun i => picLeg m i (t i)) := by
  intro y β g hg
  have hg' : ∀ i, (g i).1 = β ≫ FinPointed.proj m i := hg
  refine ⟨(β, fun i => (g i).2 (0 : Fin 1) - t i 0), ⟨rfl, fun i => Prod.ext (hg' i).symm ?_⟩, ?_⟩
  · funext (j : Fin 1)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show zpush (FinPointed.proj m i) (fun i => (g i).2 (0 : Fin 1) - t i 0) 0 + t i 0 =
      (g i).2 (0 : Fin 1)
    rw [zpush_proj]
    exact sub_add_cancel _ _
  · rintro h ⟨hP, hh⟩
    refine Prod.ext hP (funext fun i => ?_)
    have h3 := congrFun (congrArg Prod.snd (hh i)) (0 : Fin 1)
    change zpush (FinPointed.proj m i) h.2 0 + t i 0 = (g i).2 (0 : Fin 1) at h3
    rw [zpush_proj] at h3
    exact eq_sub_of_add_eq h3

def funLeg (a : natGamma.Elements) (i : Fin a.1) (t : Fin 1 → ℤ) :
    (⟨a⟩ : FunOp) ⟶ ⟨unitObj (a.2 i)⟩ :=
  (natLeg a i, t)

theorem funRelProd (a : natGamma.Elements) (t : Fin a.1 → Fin 1 → ℤ) :
    IsRelProd (funP2 ⋙ picπ) (fun i => funLeg a i (t i)) := by
  intro y β g hg
  obtain ⟨h0, ⟨h0p, h0c⟩, h0u⟩ := natRelProd a y.el β (fun i => (g i).1) hg
  have h0p' : h0.1 = β := h0p
  refine ⟨(h0, fun i => (g i).2 (0 : Fin 1) - t i 0), ⟨h0p, fun i => Prod.ext (h0c i) ?_⟩, ?_⟩
  · funext (j : Fin 1)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show zpush (FinPointed.proj a.1 i) (fun i => (g i).2 (0 : Fin 1) - t i 0) 0 + t i 0 =
      (g i).2 (0 : Fin 1)
    rw [zpush_proj]
    exact sub_add_cancel _ _
  · rintro h ⟨hP, hh⟩
    have e1 : h.1 = h0 := h0u h.1 ⟨hP, fun i => congrArg Prod.fst (hh i)⟩
    refine Prod.ext e1 (funext fun i => ?_)
    have h3 := congrFun (congrArg Prod.snd (hh i)) (0 : Fin 1)
    change zpush (FinPointed.proj a.1 i) h.2 0 + t i 0 = (g i).2 (0 : Fin 1) at h3
    rw [zpush_proj] at h3
    exact eq_sub_of_add_eq h3

theorem innerFibrations_pC : innerFibrations pC := innerFibrations_nerveMap _

theorem innerFibrations_fun : innerFibrations (qT ≫ pC) :=
  show innerFibrations (nerveMap (funP2 ⋙ picπ) ≫ up (nerve FinPointed)) from
    innerFibrations_nerveMap _

theorem isCocartesianFibration_pC : IsCocartesianFibration pC := by
  refine ⟨innerFibrations_pC, fun x g hg => ?_⟩
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hb : b = a.pt := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  subst hb
  let ψ : a ⟶ ⟨c⟩ := (φ, 0)
  exact ⟨ComposableArrows.mk₁ ψ, ComposableArrows.ext₀ rfl, pmk₁ picπ ψ, isCocartesianEdge_pC _⟩

theorem isCocartesianFibration_fun : IsCocartesianFibration (qT ≫ pC) := by
  refine ⟨innerFibrations_fun, fun x g hg => ?_⟩
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hb : b = a.el.1 := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  subst hb
  let ψ : a ⟶ ⟨⟨c, natGamma.map φ a.el.2⟩⟩ := (⟨φ, rfl⟩, 0)
  exact ⟨ComposableArrows.mk₁ ψ, ComposableArrows.ext₀ rfl, pmk₁ (funP2 ⋙ picπ) ψ,
    isCocartesianEdge_fun _⟩

theorem isInfinityOperad_pC : IsInfinityOperad pC := by
  refine ⟨innerFibrations_pC, fun x g _ hx => isCocartesianFibration_pC.2 x g hx, ?_, ?_⟩
  · intro m x e hx he
    obtain ⟨⟨a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    have ha : a = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst ha
    have key : ∀ i, ∃ t : Fin 1 → ℤ, e i = ComposableArrows.mk₁ (picLeg a i t) := by
      intro i
      obtain ⟨h1, h2, -⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hφ] at h1 h2 ⊢
      have hb : b = ⟨a⟩ := congrArg (fun z : ComposableArrows PicOp 0 => z.obj 0) h1
      subst hb
      obtain ⟨c1⟩ := c
      have hc1 : c1 = FinPointed.of 1 :=
        congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h2
      subst hc1
      replace h2 := (pmk₁ picπ φ).symm.trans h2
      have hφ' : φ.1 = FinPointed.proj a i :=
        arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h2)
      exact ⟨φ.2, congrArg ComposableArrows.mk₁ (Prod.ext hφ' rfl)⟩
    choose t ht using key
    rw [funext ht]
    exact isDiscreteRelativeLimit_nerve _ _ (picRelProd a t)
  · intro m c hc
    have hci : ∀ i, (c i).obj 0 = ⟨FinPointed.of 1⟩ := fun i =>
      congrArg PicOp.mk (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i))
    refine ⟨ComposableArrows.mk₀ (⟨FinPointed.of m⟩ : PicOp),
      fun i => ComposableArrows.mk₁ (picLeg m i 0), rfl,
      fun i => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ (hci i).symm, pmk₁ picπ _,
        isCocartesianEdge_pC _⟩⟩

theorem isInfinityOperad_fun : IsInfinityOperad (qT ≫ pC) := by
  refine ⟨innerFibrations_fun, fun x g _ hx => isCocartesianFibration_fun.2 x g hx, ?_, ?_⟩
  · intro m x e hx he
    obtain ⟨⟨a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    have ha : a.1 = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst ha
    have key : ∀ i, ∃ t : Fin 1 → ℤ, e i = ComposableArrows.mk₁ (funLeg a i t) := by
      intro i
      obtain ⟨h1, h2, -⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hφ] at h1 h2 ⊢
      have hb : b = ⟨a⟩ := congrArg (fun z : ComposableArrows FunOp 0 => z.obj 0) h1
      subst hb
      obtain ⟨⟨c1, c2⟩⟩ := c
      have hc1 : c1 = FinPointed.of 1 :=
        congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h2
      subst hc1
      replace h2 := (pmk₁ (funP2 ⋙ picπ) φ).symm.trans h2
      have hφ' : φ.1.1 = FinPointed.proj a.1 i :=
        arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h2)
      have hc2 : c2 = fun _ => a.2 i := by
        have h3 : push φ.1.1 a.2 = c2 := φ.1.2
        exact (h3.symm.trans (congrArg (fun φ => push φ a.2) hφ')).trans (push_proj a.1 i a.2)
      subst hc2
      exact ⟨φ.2, congrArg ComposableArrows.mk₁ (Prod.ext (Subtype.ext hφ') rfl)⟩
    choose t ht using key
    rw [funext ht]
    exact isDiscreteRelativeLimit_nerve _ _ (funRelProd a t)
  · intro m c hc
    let x : natGamma.Elements := ⟨FinPointed.of m, fun i => total ((c i).obj 0).el⟩
    have hci : ∀ i, (c i).obj 0 = ⟨unitObj (x.2 i)⟩ := fun i =>
      congrArg FunOp.mk (eq_unitObj _
        (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)))
    refine ⟨ComposableArrows.mk₀ (⟨x⟩ : FunOp), fun i => ComposableArrows.mk₁ (funLeg x i 0), rfl,
      fun i => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ (hci i).symm,
        pmk₁ (funP2 ⋙ picπ) _, isCocartesianEdge_fun _⟩⟩

theorem isOMonoidal_pC : IsOMonoidal (𝟙 finPointedNerve.{0}) pC :=
  ⟨FunctionOperadSanity.isInfinityOperad_comm, isCocartesianFibration_pC,
    by simpa using isInfinityOperad_pC,
    fun _ he => ⟨he.1, FunctionOperadSanity.isCocartesianEdge_id _⟩⟩

theorem isInvertibleEdge_mk₁ {C : Type} [Category.{0} C] {x y : C} (f : x ⟶ y) [IsIso f] :
    (nerve C).IsInvertibleEdge (ComposableArrows.mk₁ f) := by
  have h₁ : Nonempty (Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f))
      (nerve.edgeMk (𝟙 _))) := (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)
  have h₂ : Nonempty (Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f)
      (nerve.edgeMk (𝟙 _))) := (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)
  rw [nerve.edgeMk_id] at h₁ h₂
  exact ⟨Edge.InvStruct.ofEq ⟨nerve.edgeMk (inv f), h₁.some, h₂.some⟩ rfl⟩

theorem isIso_of_invStruct {D : Type} [Category.{0} D] {x y : D} (f : x ⟶ y)
    (I : Edge.InvStruct (nerve.edgeMk f)) : IsIso f := by
  have h₁ := (nerve.homEquiv_comp I.homInvId).trans (nerve.homEquiv_id _)
  have h₂ := (nerve.homEquiv_comp I.invHomId).trans (nerve.homEquiv_id _)
  rw [nerve.homEquiv_edgeMk] at h₁ h₂
  exact ⟨⟨nerve.homEquiv I.inv, h₁, h₂⟩⟩

instance (X : SSet.{0}) : IsIso (down X) := ⟨⟨up X, rfl, rfl⟩⟩

theorem innerFibrations_qT : innerFibrations qT :=
  innerFibrations.comp_mem _ _ (innerFibrations_nerveMap funP2)
    (FunctionOperadSanity.innerFibrations_of_isIso (down (nerve PicOp)))

theorem isIsofibration_qT : IsIsofibration qT := by
  refine ⟨innerFibrations_qT, fun x e he hinv => ?_⟩
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hb : b = funP2.obj X := congrArg (fun z : ComposableArrows PicOp 0 => z.obj 0) he
  subst hb
  obtain ⟨I⟩ := hinv
  have : IsIso α := isIso_of_invStruct α (I.ofEq rfl)
  have hi : α.1 ≫ (inv α).1 = 𝟙 _ := congrArg Prod.fst (IsIso.hom_inv_id α)
  have hi' : (inv α).1 ≫ α.1 = 𝟙 _ := congrArg Prod.fst (IsIso.inv_hom_id α)
  let a1 : X.el.1 ⟶ c.pt := α.1
  let b1 : c.pt ⟶ X.el.1 := (inv α).1
  let y : FunOp := ⟨⟨c.pt, push a1 X.el.2⟩⟩
  let α' : X ⟶ y := (⟨a1, rfl⟩, α.2)
  let β' : y ⟶ X := (⟨b1, (push_comp a1 b1 X.el.2).symm.trans
      ((congrArg (fun φ => push φ X.el.2) hi).trans (push_id _ _))⟩, (inv α).2)
  have e1 := congrArg Prod.snd (IsIso.hom_inv_id α)
  have e2 := congrArg Prod.snd (IsIso.inv_hom_id α)
  have : IsIso α' := ⟨⟨β', Prod.ext (Subtype.ext hi) e1, Prod.ext (Subtype.ext hi') e2⟩⟩
  exact ⟨ComposableArrows.mk₁ α', ComposableArrows.ext₀ rfl,
    (nerveMap_mk₁ funP2 α').trans rfl, isInvertibleEdge_mk₁ α'⟩

theorem isIsofibration_natOp : IsIsofibration natOpProj := by
  refine ⟨innerFibrations_nerveMap _, fun x e he hinv => ?_⟩
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨e⟩ := e
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hb : b = X.1 := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) he
  subst hb
  obtain ⟨I⟩ := hinv
  have : IsIso α := isIso_of_invStruct α ((I.map (down (nerve FinPointed))).ofEq rfl)
  let y : natGamma.Elements := ⟨c, push α X.2⟩
  let α' : X ⟶ y := ⟨α, rfl⟩
  let β' : y ⟶ X := ⟨inv α, by
      exact (push_comp α (inv α) X.2).symm.trans
        ((congrArg (fun φ => push φ X.2) (IsIso.hom_inv_id α)).trans (push_id _ _))⟩
  have : IsIso α' := ⟨⟨β', Subtype.ext (IsIso.hom_inv_id α), Subtype.ext (IsIso.inv_hom_id α)⟩⟩
  exact ⟨ComposableArrows.mk₁ α', ComposableArrows.ext₀ rfl, natOpProj_mk₁ α',
    isInvertibleEdge_mk₁ α'⟩


theorem mkF_h {W : Type} [Category.{0} W] {σ : W ⥤ natGamma.Elements} {τ : W ⥤ PicOp}
    (hf : σ ⋙ CategoryOfElements.π natGamma = τ ⋙ picπ) (k : W) :
    (⟨(σ.obj k).1⟩ : PicOp) = τ.obj k :=
  congrArg PicOp.mk (Functor.congr_obj hf k)

theorem conj_fst {X X' Y Y' : PicOp} (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) :
    (eqToHom hX ≫ f ≫ eqToHom hY).1 =
      eqToHom (congrArg PicOp.pt hX) ≫ f.1 ≫ eqToHom (congrArg PicOp.pt hY) := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem mkF_hm {W : Type} [Category.{0} W] {σ : W ⥤ natGamma.Elements} {τ : W ⥤ PicOp}
    (hf : σ ⋙ CategoryOfElements.π natGamma = τ ⋙ picπ) {k k' : W} (φ : k ⟶ k') :
    (σ.map φ).1 = (eqToHom (mkF_h hf k) ≫ τ.map φ ≫ eqToHom (mkF_h hf k').symm).1 := by
  rw [conj_fst]
  exact Functor.congr_hom hf φ

def mkF {W : Type} [Category.{0} W] (σ : W ⥤ natGamma.Elements) (τ : W ⥤ PicOp)
    (hf : σ ⋙ CategoryOfElements.π natGamma = τ ⋙ picπ) : W ⥤ FunOp where
  obj k := ⟨σ.obj k⟩
  map {k k'} φ := (σ.map φ, (eqToHom (mkF_h hf k) ≫ τ.map φ ≫ eqToHom (mkF_h hf k').symm).2)
  map_id k := Prod.ext (σ.map_id k) (by
    rw [τ.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl)
  map_comp {k k' k''} φ ψ := Prod.ext (σ.map_comp φ ψ) (by
    show (eqToHom (mkF_h hf k) ≫ τ.map (φ ≫ ψ) ≫ eqToHom (mkF_h hf k'').symm).2 =
      zpush (σ.map ψ).1 (eqToHom (mkF_h hf k) ≫ τ.map φ ≫ eqToHom (mkF_h hf k').symm).2 +
        (eqToHom (mkF_h hf k') ≫ τ.map ψ ≫ eqToHom (mkF_h hf k'').symm).2
    rw [mkF_hm hf ψ, τ.map_comp]
    have : eqToHom (mkF_h hf k) ≫ (τ.map φ ≫ τ.map ψ) ≫ eqToHom (mkF_h hf k'').symm =
        (eqToHom (mkF_h hf k) ≫ τ.map φ ≫ eqToHom (mkF_h hf k').symm) ≫
          (eqToHom (mkF_h hf k') ≫ τ.map ψ ≫ eqToHom (mkF_h hf k'').symm) := by simp
    rw [this]
    rfl)

theorem mkF_congr {W : Type} [Category.{0} W] {σ σ' : W ⥤ natGamma.Elements} {τ τ' : W ⥤ PicOp}
    (h₁ : σ = σ') (h₂ : τ = τ') (hf : σ ⋙ CategoryOfElements.π natGamma = τ ⋙ picπ)
    (hf' : σ' ⋙ CategoryOfElements.π natGamma = τ' ⋙ picπ) : mkF σ τ hf = mkF σ' τ' hf' := by
  subst h₁ h₂
  rfl

theorem pb_cond {m : SimplexCategoryᵒᵖ} (x : (pullback natOpProj pC).obj m) :
    (pullback.fst natOpProj pC).app m x ⋙ CategoryOfElements.π natGamma =
      (pullback.snd natOpProj pC).app m x ⋙ picπ :=
  congrArg ULift.down
    (congrArg (fun φ => φ.app m x) (pullback.condition (f := natOpProj) (g := pC)))

def alphaF : pullback natOpProj pC ⟶ nerve FunOp where
  app m := TypeCat.ofHom fun x => mkF ((pullback.fst natOpProj pC).app m x)
    ((pullback.snd natOpProj pC).app m x) (pb_cond x)
  naturality m m' θ := by
    ext x
    have e1 := NatTrans.naturality_apply (pullback.fst natOpProj pC) θ x
    have e2 := NatTrans.naturality_apply (pullback.snd natOpProj pC) θ x
    refine (mkF_congr e1 e2 (pb_cond _) ?_).trans ?_
    · rw [← e1, ← e2]
      exact pb_cond _
    · rfl

theorem alpha_fst : alphaF ≫ p1 = pullback.fst natOpProj pC := by
  ext m x
  rfl

theorem alpha_snd : alphaF ≫ qT = pullback.snd natOpProj pC := by
  ext m x
  change mkF _ _ (pb_cond x) ⋙ funP2 = _
  exact CategoryTheory.Functor.ext (mkF_h (pb_cond x))
    (fun k k' φ => Prod.ext (mkF_hm (pb_cond x) φ) rfl)

theorem conj_snd_self {X Y : PicOp} (h : X = X) (h' : Y = Y) (g : X ⟶ Y) :
    (eqToHom h ≫ g ≫ eqToHom h').2 = g.2 := by
  simp

theorem conj_snd_self' {x y : FunOp} (h : x = x) (h' : y = y) (g : x ⟶ y) :
    (eqToHom h ≫ g ≫ eqToHom h').2 = g.2 := by
  simp

theorem conj_fst_self' {x y : FunOp} (h : x = x) (h' : y = y) (g : x ⟶ y) :
    (eqToHom h ≫ g ≫ eqToHom h').1 = g.1 := by
  simp

theorem lift_alpha : pullback.lift p1 qT p1_natOpProj ≫ alphaF = 𝟙 _ := by
  ext m y
  have e1 := congrArg (fun φ => φ.app m y) (pullback.lift_fst p1 qT p1_natOpProj)
  have e2 := congrArg (fun φ => φ.app m y) (pullback.lift_snd p1 qT p1_natOpProj)
  refine (mkF_congr e1 e2 (by exact pb_cond _) rfl).trans ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun k k' φ => Prod.ext ?_ ?_)
  · exact (conj_fst_self' _ _ _).symm
  · exact (conj_snd_self _ _ _).trans (conj_snd_self' _ _ _).symm

theorem hom_ext_fun {Z : SSet.{0}} {f f' : Z ⟶ nerve FunOp} (h₁ : f ≫ p1 = f' ≫ p1)
    (h₂ : f ≫ qT = f' ≫ qT) : f = f' := by
  have e : ∀ k : Z ⟶ nerve FunOp, k = pullback.lift (k ≫ p1) (k ≫ qT)
      (by rw [Category.assoc, Category.assoc, p1_natOpProj]) ≫ alphaF := fun k => by
    rw [show pullback.lift (k ≫ p1) (k ≫ qT) (by rw [Category.assoc, Category.assoc,
      p1_natOpProj]) = k ≫ pullback.lift p1 qT p1_natOpProj from
        pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
          (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]),
      Category.assoc, lift_alpha, Category.comp_id]
  calc f = _ := e f
    _ = _ := by
      congr 1
      exact pullback.hom_ext (by rw [pullback.lift_fst, pullback.lift_fst, h₁])
        (by rw [pullback.lift_snd, pullback.lift_snd, h₂])
    _ = f' := (e f').symm

theorem elem_edge_ext (u u' : (nerve natGamma.Elements) _⦋1⦌)
    (h0 : (nerve natGamma.Elements).δ 1 u = (nerve natGamma.Elements).δ 1 u')
    (h1 : natOpProj.app _ u = natOpProj.app _ u') : u = u' := by
  obtain ⟨e, e1, φ, rfl⟩ := ComposableArrows.mk₁_surjective u
  obtain ⟨e', e1', φ', rfl⟩ := ComposableArrows.mk₁_surjective u'
  have he : e = e' := congrArg (fun z : ComposableArrows natGamma.Elements 0 => z.obj 0) h0
  subst he
  rw [natOpProj_mk₁, natOpProj_mk₁] at h1
  have h2 := congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h1
  obtain ⟨Y, v⟩ := e1
  obtain ⟨Y', v'⟩ := e1'
  have hY : Y = Y' := congrArg Arrow.right h2
  subst hY
  have hφ : φ.1 = φ'.1 := arrow_eq h2
  have hv : v = v' := by
    have h3 : push φ.1 e.2 = v := φ.2
    have h4 : push φ'.1 e.2 = v' := φ'.2
    rw [← h3, ← h4, hφ]
  subst hv
  exact congrArg ComposableArrows.mk₁ (Subtype.ext hφ)

def sec {O'' : SSet.{0}} (g : O'' ⟶ finPointedNerve.{0}) : O'' ⟶ pullback g pC :=
  pullback.lift (𝟙 O'') (g ≫ secS) (by rw [Category.id_comp, Category.assoc, secS_pC,
    Category.comp_id])

theorem secS_vertex (w : Δ[0] ⟶ nerve PicOp) : w ≫ pC ≫ secS = w := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  obtain ⟨a, ha⟩ := ComposableArrows.mk₀_surjective (SSet.yonedaEquiv w)
  change (pC ≫ secS).app _ (SSet.yonedaEquiv w) = _
  rw [ha]
  exact ComposableArrows.ext₀ rfl

theorem sec_vertex {O'' : SSet.{0}} (g : O'' ⟶ finPointedNerve.{0}) (v : Δ[0] ⟶ pullback g pC) :
    v ≫ pullback.fst g pC ≫ sec g = v := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, sec, pullback.lift_fst, Category.comp_id]
  · simp only [sec, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc (pullback.fst g pC), pullback.condition, Category.assoc,
      ← Category.assoc v, secS_vertex]

theorem key_const {O'' Z : SSet.{0}} (g : O'' ⟶ finPointedNerve.{0})
    (H : pullback g pC ⊗ Z ⟶ nerve FunOp) (hH : H ≫ qT = fst _ _ ≫ pullback.snd g pC) :
    ((pullback.fst g pC ≫ sec g) ▷ Z) ≫ H ≫ p1 = H ≫ p1 := by
  have hv : ∀ y : (pullback g pC ⊗ Z) _⦋0⦌, ((pullback.fst g pC ≫ sec g) ▷ Z).app _ y = y := by
    intro y
    have h : SSet.yonedaEquiv.symm y ≫ ((pullback.fst g pC ≫ sec g) ▷ Z) =
        SSet.yonedaEquiv.symm y := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst]
        simpa only [Category.assoc] using sec_vertex g (SSet.yonedaEquiv.symm y ≫ fst _ _)
      · rw [Category.assoc, whiskerRight_snd]
    have := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  have hb : ((pullback.fst g pC ≫ sec g) ▷ Z) ≫ H ≫ p1 ≫ natOpProj = H ≫ p1 ≫ natOpProj := by
    rw [p1_natOpProj, ← Category.assoc H, hH, ← Category.assoc, whiskerRight_fst_assoc]
    simp only [Category.assoc, sec, pullback.lift_snd_assoc, secS_pC, Category.comp_id]
    rw [pullback.condition]
  apply nerve_hom_ext
  intro z
  apply elem_edge_ext
  · rw [FunctionOperadSanity.δ_app, FunctionOperadSanity.δ_app]
    change (H ≫ p1).app _ (((pullback.fst g pC ≫ sec g) ▷ Z).app _ _) = _
    rw [hv]
  · exact congrArg (fun φ => φ.app _ z) hb

theorem toHom_over {A S Q : SSet.{0}} {f : A ⟶ S} {q : Q ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have h := uncurry_fiber_comp (q := q) (fB := f) (SSet.yonedaEquiv.symm v)
  unfold relativeFunctorSpace.toHom homOfVertex
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, h]
  simp

def liftFiber {B Q S Z : SSet.{0}} {fB : B ⟶ S} {q : Q ⟶ S} (K : B ⊗ Z ⟶ Q)
    (hK : K ≫ q = fst B Z ≫ fB) : Z ⟶ relativeFunctorSpace fB q :=
  pullback.lift (curry K) (stdSimplex.isTerminalObj₀.from Z) (by
    rw [← curry_natural_right, hK]
    have e : curry (fst B Δ[0] ≫ fB) = const (SSet.yonedaEquiv (curry (fst B Δ[0] ≫ fB))) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    change _ = stdSimplex.isTerminalObj₀.from Z ≫ const (SSet.yonedaEquiv (curry (fst B Δ[0] ≫ fB)))
    rw [← e, ← curry_natural_left]
    congr 1)

def liftAlg {B Q S Z : SSet.{0}} (fB : B ⟶ S) (q : Q ⟶ S) (IB : B _⦋1⦌ → Prop)
    (IQ : Q _⦋1⦌ → Prop) (hI : ∀ e e', IB e → q.app _ e' = fB.app _ e → IQ e')
    (φ : Z ⟶ relativeFunctorSpace fB q) : Z ⟶ (edgePreservingFunctors fB q IB IQ : SSet.{0}) :=
  Subcomplex.lift φ (by
    rintro m _ ⟨x, rfl⟩
    refine InfinityOperad.Aux.mem_largestWith_of_forall fun g e he => hI e _ he ?_
    exact congrArg (fun k => k.app _ e)
      (toHom_over ((relativeFunctorSpace fB q).map g.op (φ.app _ x))))

theorem isNorm_funPic :
    IsNorm (𝟙 finPointedNerve.{0}) pC qT natOpProj alphaF where
  monoidal := isOMonoidal_pC
  isofibration := ⟨isIsofibration_qT, isIsofibration_natOp⟩
  operad := ⟨by simpa only [Category.comp_id] using isInfinityOperad_fun,
    by simpa only [Category.comp_id] using isInfinityOperad_natOp⟩
  inert := ⟨fun e he => ⟨he.1, by simpa only [Category.comp_id] using isCocartesianEdge_pC _⟩,
    fun e he => ⟨he.1, FunctionOperadSanity.isCocartesianEdge_id _⟩⟩
  over := alpha_snd
  universal O'' pO'' g _ hg := by
    intro A B
    have hΨc : ((pullback.fst g pC ▷ _) ≫
        uncurry (A.ι ≫ pullback.fst ((ihom O'').map natOpProj) _)) ≫ natOpProj =
        (fst _ _ ≫ pullback.snd g pC) ≫ pC := by
      rw [Category.assoc, uncurry_fiber_comp, whiskerRight_fst_assoc, pullback.condition,
        Category.assoc]
    let Ψ : pullback g pC ⊗ (A : SSet.{0}) ⟶ pullback natOpProj pC :=
      pullback.lift _ _ hΨc
    have hΨα : (Ψ ≫ alphaF) ≫ qT = fst _ _ ≫ pullback.snd g pC := by
      rw [Category.assoc, alpha_snd, pullback.lift_snd]
    have hIB : ∀ e e', IsInertOver (pullback.snd g pC ≫ pC ≫ 𝟙 _) e →
        qT.app _ e' = (pullback.snd g pC).app _ e → IsInertOver (qT ≫ pC ≫ 𝟙 _) e' :=
      fun e e' he h => ⟨by
        have := he.1
        simp only [Category.comp_id] at this ⊢
        change FinPointed.inert (pC.app _ (qT.app _ e')).down.hom
        rw [h]
        exact this, by simpa only [Category.comp_id] using isCocartesianEdge_fun e'⟩
    have hIA : ∀ e e', IsInertOver pO'' e → natOpProj.app _ e' = g.app _ e →
        IsInertOver (natOpProj ≫ 𝟙 _) e' :=
      fun e e' he h => ⟨by
        have := (hg.2 e he).1
        change FinPointed.inert (natOpProj.app _ e').down.hom
        rw [h]
        exact this, by simpa only [Category.comp_id] using isCocartesianEdge_natOp e'⟩
    let θ : (A : SSet.{0}) ⟶ B := liftAlg _ _ _ _ hIB (liftFiber _ hΨα)
    let H := uncurry (B.ι ≫ pullback.fst ((ihom (pullback g pC)).map qT) _)
    have hH : H ≫ qT = fst _ _ ≫ pullback.snd g pC := uncurry_fiber_comp _
    have hK : ((sec g ▷ _) ≫ H ≫ p1) ≫ natOpProj = fst O'' (B : SSet.{0}) ≫ g := by
      rw [Category.assoc, Category.assoc, p1_natOpProj, ← Category.assoc H, hH,
        ← Category.assoc, whiskerRight_fst_assoc]
      simp only [Category.assoc, sec, pullback.lift_snd_assoc, secS_pC, Category.comp_id]
    let θ' : (B : SSet.{0}) ⟶ A := liftAlg _ _ _ _ hIA (liftFiber _ hK)
    have hθ : θ ≫ B.ι ≫ pullback.fst ((ihom (pullback g pC)).map qT) _ = curry (Ψ ≫ alphaF) := by
      have : θ ≫ B.ι = liftFiber _ hΨα := rfl
      rw [← Category.assoc, this]
      exact pullback.lift_fst _ _ _
    have hθ' : θ' ≫ A.ι ≫ pullback.fst ((ihom O'').map natOpProj) _ =
        curry ((sec g ▷ _) ≫ H ≫ p1) := by
      have : θ' ≫ A.ι = liftFiber _ hK := rfl
      rw [← Category.assoc, this]
      exact pullback.lift_fst _ _ _
    refine ⟨θ, ⟨Ψ, by rw [pullback.lift_fst, uncurry_eq], pullback.lift_snd _ _ _,
      by rw [hθ, uncurry_curry]⟩, ?_⟩
    have hfA : ∀ {Z : SSet.{0}} (a b : Z ⟶ (A : SSet.{0})),
        uncurry (a ≫ A.ι ≫ pullback.fst ((ihom O'').map natOpProj) _) =
        uncurry (b ≫ A.ι ≫ pullback.fst ((ihom O'').map natOpProj) _) → a = b := by
      intro Z a b h
      rw [← cancel_mono A.ι]
      apply pullback.hom_ext
      · simpa only [Category.assoc] using uncurry_injective h
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hfB : ∀ {Z : SSet.{0}} (a b : Z ⟶ (B : SSet.{0})),
        uncurry (a ≫ B.ι ≫ pullback.fst ((ihom (pullback g pC)).map qT) _) =
        uncurry (b ≫ B.ι ≫ pullback.fst ((ihom (pullback g pC)).map qT) _) → a = b := by
      intro Z a b h
      rw [← cancel_mono B.ι]
      apply pullback.hom_ext
      · simpa only [Category.assoc] using uncurry_injective h
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let e : (A : SSet.{0}) ≅ B :=
      { hom := θ
        inv := θ'
        hom_inv_id := hfA _ _ (by
          rw [Category.assoc, hθ', uncurry_natural_left, uncurry_curry, Category.id_comp,
            whisker_exchange_assoc, ← Category.assoc (pullback g pC ◁ θ), ← uncurry_natural_left,
            hθ, uncurry_curry, Category.assoc, alpha_fst]
          simp only [Ψ]
          rw [pullback.lift_fst, ← Category.assoc, ← comp_whiskerRight, sec, pullback.lift_fst,
            id_whiskerRight, Category.id_comp])
        inv_hom_id := hfB _ _ (by
          rw [Category.assoc, hθ, uncurry_natural_left, uncurry_curry, Category.id_comp]
          apply hom_ext_fun
          · rw [Category.assoc, Category.assoc, alpha_fst]
            simp only [Ψ]
            rw [pullback.lift_fst, ← Category.assoc, whisker_exchange, Category.assoc,
              ← uncurry_natural_left, hθ', uncurry_curry, ← Category.assoc, ← comp_whiskerRight]
            exact key_const g H hH
          · rw [Category.assoc, Category.assoc, alpha_snd]
            simp only [Ψ]
            rw [pullback.lift_snd, hH]
            simp) }
    exact isCategoricalEquivalence_of_iso e

end PicModel

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FunctionOperad
