import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory

open CategoryTheory Limits SymmetricSpectrum
universe w v u

noncomputable section

namespace DerivedCategoryWidening

section Generic
variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

lemma isIso_trueHomotopy_map (k : ℤ) {X Y : C} (f : X ⟶ Y)
    (hf : S.stableEquivalence f) : IsIso ((S.trueHomotopy k).map f) :=
  S.isIso_naive k _ (S.stableEquivalence_Q f hf) (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)

lemma trueHomotopy_map_eq_zero_of_naive {k : ℤ} {A B : C} (g : A ⟶ B)
    (hA : S.IsOmegaSpectrum A) (hg : (S.naive k).map g = 0) : (S.trueHomotopy k).map g = 0 := by
  have : IsIso ((S.naive k).map (S.η.app A)) :=
    S.isIso_naive k _ (S.stableEquivalence_η A) hA (S.isOmegaSpectrum_Q A)
  have e : (S.naive k).map (S.η.app A) ≫ (S.trueHomotopy k).map g = 0 := by
    show (S.naive k).map (S.η.app A) ≫ (S.naive k).map (S.Q.map g) = 0
    rw [← Functor.map_comp, ← S.η.naturality g, Functor.map_comp, Functor.id_map, hg, zero_comp]
  exact (cancel_epi ((S.naive k).map (S.η.app A))).1 (e.trans comp_zero.symm)

lemma trueHomotopy_map_eq_zero_of_comm {k : ℤ} {A B A' B' : C} (g : A ⟶ B)
    (g' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (w : g ≫ b = a ≫ g')
    (hb : S.stableEquivalence b) (hg' : (S.trueHomotopy k).map g' = 0) :
    (S.trueHomotopy k).map g = 0 := by
  have := isIso_trueHomotopy_map S k b hb
  rw [← cancel_mono ((S.trueHomotopy k).map b), zero_comp, ← Functor.map_comp, w,
    Functor.map_comp, hg', comp_zero]

def etaArrow {X Y : C} (f : X ⟶ Y) : Arrow.mk f ⟶ Arrow.mk (S.Q.map f) :=
  Arrow.homMk (S.η.app X) (S.η.app Y) (S.η.naturality f).symm

lemma trueHomotopy_map_fiberProj_comp (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.trueHomotopy k).map (S.fiberProj.app (Arrow.mk f) ≫ f) = 0 := by
  refine trueHomotopy_map_eq_zero_of_comm S _
    (S.fiberProj.app (Arrow.mk (S.Q.map f)) ≫ S.Q.map f) (S.fiber.map (etaArrow S f))
    (S.η.app Y) ?_ (S.stableEquivalence_η Y) ?_
  · have n₁ := S.fiberProj.naturality (etaArrow S f)
    have n₂ : f ≫ S.η.app Y = S.η.app X ≫ S.Q.map f := S.η.naturality f
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.Q.map f) n₁.symm).trans
        (Category.assoc _ _ _))))
  · apply trueHomotopy_map_eq_zero_of_naive S _
      (S.isOmegaSpectrum_fiber (S.isOmegaSpectrum_Q X) (S.isOmegaSpectrum_Q Y))
    obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
    have h : (S.naive (1 + k')).map (S.fiberProj.app (Arrow.mk (S.Q.map f))) ≫
        (S.naive (1 + k')).map (S.Q.map f) = 0 :=
      (S.exact_naive_fiber k' (S.Q.map f)).toIsComplex.zero 0
    exact ((S.naive (1 + k')).map_comp _ _).trans h

lemma isIso_trueLoop (k : ℤ) (Y : C) : IsIso ((S.trueLoop k).app Y) := by
  have h₁ : IsIso ((S.naiveLoop k).inv.app (S.Q.obj Y)) := ((S.naiveLoop k).app _).isIso_inv
  have h₂ : IsIso ((S.comparison k).app (S.loop.obj (S.Q.obj Y))) :=
    S.isIso_naive k _ (S.stableEquivalence_η _)
      (S.isOmegaSpectrum_loop (S.isOmegaSpectrum_Q Y)) (S.isOmegaSpectrum_Q _)
  have h₃ : IsIso ((S.loop ⋙ S.trueHomotopy k).map (S.η.app Y)) :=
    isIso_trueHomotopy_map S k _ (S.stableEquivalence_loop _ (S.stableEquivalence_η _))
  exact IsIso.comp_isIso' (IsIso.comp_isIso' h₁ h₂) (@IsIso.inv_isIso _ _ _ _ _ h₃)

lemma coneConnecting_comp_trueHomotopy_map (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    S.coneConnecting k f ≫ (S.trueHomotopy k).map f = 0 := by
  have hi := isIso_trueHomotopy_map S k _ (S.stableEquivalence_fiberToLoopCone (Arrow.mk f))
  have e : (S.trueHomotopy k).map (S.fiberToLoopCone.app (Arrow.mk f) ≫
      S.loop.map (S.coneProj.app (Arrow.mk f))) =
        (S.trueHomotopy k).map (S.fiberProj.app (Arrow.mk f) ≫ S.adj.unit.app X) :=
    S.map_fiberToLoopCone_comp_loop_map_coneProj k (Arrow.mk f)
  have u : S.adj.unit.app X ≫ S.loop.map (S.susp.map f) = f ≫ S.adj.unit.app Y :=
    (S.adj.unit.naturality f).symm
  have h₀ : (S.trueHomotopy k).map (S.fiberToLoopCone.app (Arrow.mk f)) ≫
      (S.trueHomotopy k).map (S.loop.map (S.coneProj.app (Arrow.mk f) ≫ S.susp.map f)) = 0 :=
    calc _ = (S.trueHomotopy k).map (S.fiberToLoopCone.app (Arrow.mk f) ≫
          S.loop.map (S.coneProj.app (Arrow.mk f)) ≫ S.loop.map (S.susp.map f)) :=
          ((S.trueHomotopy k).map_comp _ _).symm.trans (congrArg
            (fun t => (S.trueHomotopy k).map (S.fiberToLoopCone.app (Arrow.mk f) ≫ t))
            (S.loop.map_comp _ _))
      _ = (S.trueHomotopy k).map (S.fiberToLoopCone.app (Arrow.mk f) ≫
          S.loop.map (S.coneProj.app (Arrow.mk f))) ≫
            (S.trueHomotopy k).map (S.loop.map (S.susp.map f)) :=
          (congrArg (S.trueHomotopy k).map (Category.assoc _ _ _).symm).trans
            ((S.trueHomotopy k).map_comp _ _)
      _ = (S.trueHomotopy k).map (S.fiberProj.app (Arrow.mk f) ≫ S.adj.unit.app X) ≫
            (S.trueHomotopy k).map (S.loop.map (S.susp.map f)) := congrArg (· ≫ _) e
      _ = (S.trueHomotopy k).map (S.fiberProj.app (Arrow.mk f) ≫ f) ≫
            (S.trueHomotopy k).map (S.adj.unit.app Y) :=
          ((S.trueHomotopy k).map_comp _ _).symm.trans ((congrArg (S.trueHomotopy k).map
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) u).trans
              (Category.assoc _ _ _).symm))).trans ((S.trueHomotopy k).map_comp _ _))
      _ = 0 := (congrArg (· ≫ _) (trueHomotopy_map_fiberProj_comp S k f)).trans zero_comp
  have h₁ : (S.trueHomotopy k).map
      (S.loop.map (S.coneProj.app (Arrow.mk f) ≫ S.susp.map f)) = 0 :=
    (cancel_epi _).1 (h₀.trans comp_zero.symm)
  have hL := isIso_trueLoop S k (S.susp.obj Y)
  have h₂ : (S.trueHomotopy (1 + k)).map (S.coneProj.app (Arrow.mk f) ≫ S.susp.map f) = 0 :=
    (cancel_mono ((S.trueLoop k).app (S.susp.obj Y))).1 (((S.trueLoop k).naturality _).trans
      ((congrArg (_ ≫ ·) h₁).trans (comp_zero.trans zero_comp.symm)))
  have n : (S.suspIso k X).inv ≫ (S.trueHomotopy k).map f =
      (S.trueHomotopy (1 + k)).map (S.susp.map f) ≫ (S.suspIso k Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (S.trueSusp k).naturality f
  show ((S.trueHomotopy (1 + k)).map (S.coneProj.app (Arrow.mk f)) ≫ (S.suspIso k X).inv) ≫
    (S.trueHomotopy k).map f = 0
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (((S.trueHomotopy (1 + k)).map_comp _ _).symm.trans h₂)).trans zero_comp)))

lemma trueHomotopy_map_coneIncl_comp_coneProj (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.trueHomotopy k).map (S.coneIncl.app (Arrow.mk f) ≫ S.coneProj.app (Arrow.mk f)) = 0 := by
  refine trueHomotopy_map_eq_zero_of_comm S _
    (S.coneIncl.app (Arrow.mk (S.Q.map f)) ≫ S.coneProj.app (Arrow.mk (S.Q.map f))) (S.η.app Y)
    (S.susp.map (S.η.app X)) ?_
    (S.stableEquivalence_susp _ (S.stableEquivalence_η X)) ?_
  · have n₁ := S.coneIncl.naturality (etaArrow S f)
    have n₂ := S.coneProj.naturality (etaArrow S f)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₂.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁.symm).trans (Category.assoc _ _ _))))
  · apply trueHomotopy_map_eq_zero_of_naive S _ (S.isOmegaSpectrum_Q Y)
    have h : (S.naive k).map (S.coneIncl.app (Arrow.mk (S.Q.map f))) ≫
        (S.naive k).map (S.coneProj.app (Arrow.mk (S.Q.map f))) = 0 :=
      (S.exact_naive_cone k (S.Q.map f)).toIsComplex.zero 1
    exact ((S.naive k).map_comp _ _).trans h

lemma trueHomotopy_map_coneIncl_comp_coneConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.trueHomotopy (1 + k)).map (S.coneIncl.app (Arrow.mk f)) ≫ S.coneConnecting k f = 0 := by
  show _ ≫ (S.trueHomotopy (1 + k)).map (S.coneProj.app (Arrow.mk f)) ≫ (S.suspIso k X).inv = 0
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (((S.trueHomotopy (1 + k)).map_comp
    _ _).symm.trans (trueHomotopy_map_coneIncl_comp_coneProj S (1 + k) f))).trans zero_comp)

variable {S} {R : RingSpectrum S} {M : R.Mod} {k : ℤ} {x : (S.trueHomotopy k).obj (R.forget.obj M)}
  (lam : R.LeftMultiplication M x)

theorem map_act_freeClass {l : ℤ} (w : (S.trueHomotopy l).obj R.spectrum) :
    (S.trueHomotopy (k + l)).map (R.forget.map lam.hom)
      (R.act (R.free lam.n lam.m) rfl (R.freeClass lam.n lam.m lam.hk) w) = R.act M rfl x w := by
  rw [R.map_act, lam.map_freeClass]

theorem todaBracket_eq_empty_of_act_ne_zero {l j : ℤ} (y : (S.trueHomotopy l).obj R.spectrum)
    (z : (S.trueHomotopy j).obj R.spectrum) (hxy : R.act M rfl x y ≠ 0) :
    lam.todaBracket y z = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun α ⟨yt, h1, _⟩ => hxy ?_
  have z0 : S.coneConnecting (k + l) (R.forget.mapArrow.obj lam.arrow).hom ≫
      (S.trueHomotopy (k + l)).map (R.forget.map lam.hom) = 0 :=
    coneConnecting_comp_trueHomotopy_map S _ _
  have hz := (Category.assoc ((S.trueHomotopy (1 + (k + l))).map (R.forgetCone lam.arrow).hom)
    _ _).trans ((congrArg (_ ≫ ·) z0).trans comp_zero)
  rw [← map_act_freeClass lam y, ← h1, RingSpectrum.LeftMultiplication.connecting,
    ← CategoryTheory.comp_apply]
  refine (congrArg (fun φ => φ yt) (congrArg ConcreteCategory.hom hz)).trans ?_
  rfl

lemma act_connecting_eq_zero {a j e : ℤ} (he : 1 + a + j = e)
    (yt : (S.trueHomotopy (1 + a)).obj (R.forget.obj lam.quotient))
    (z : (S.trueHomotopy j).obj R.spectrum) (α : (S.trueHomotopy e).obj (R.forget.obj M))
    (hα : (S.trueHomotopy e).map (R.forget.map lam.quotientIncl) α = R.act lam.quotient he yt z) :
    R.act (R.free lam.n lam.m) (rfl : a + j = a + j) (lam.connecting a yt) z = 0 := by
  obtain rfl : e = 1 + (a + j) := by omega
  have h0 := trueHomotopy_map_coneIncl_comp_coneConnecting S (a + j) (R.forget.map lam.hom)
  have hc : (S.trueHomotopy (1 + (a + j))).map (R.forget.map lam.quotientIncl) ≫
      lam.connecting (a + j) = 0 := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.coneConnecting (a + j)
      (R.forget.map lam.hom)) (((S.trueHomotopy (1 + (a + j))).map_comp _ _).symm.trans
        (congrArg (S.trueHomotopy (1 + (a + j))).map (R.forget_coneIncl lam.arrow)))).trans h0)
  have e₁ :
      lam.connecting (a + j) ((S.trueHomotopy _).map (R.forget.map lam.quotientIncl) α) = 0 := by
    rw [← CategoryTheory.comp_apply, hc]
    rfl
  rw [hα] at e₁
  rw [← e₁]
  exact (R.connecting_act lam.arrow rfl yt z).symm

theorem todaBracket_eq_empty_of_act_ne_zero_right {l j : ℤ}
    (y : (S.trueHomotopy l).obj R.spectrum) (z : (S.trueHomotopy j).obj R.spectrum)
    (hyz : R.act R.self rfl y z ≠ 0) : lam.todaBracket y z = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun α ⟨yt, h1, h2⟩ => hyz ?_
  have h := act_connecting_eq_zero lam rfl yt z α h2
  rw [h1, R.act_assoc _ rfl rfl rfl (by omega)] at h
  refine (R.act_freeClass_bijective lam.n lam.m lam.hk (b := l + j) (d := k + l + j)
    (by omega)).1 ?_
  rw [map_zero]
  exact h

end Generic

end DerivedCategoryWidening
