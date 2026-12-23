import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type affine `E₈` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches elliptic `E₈` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[-1]`. -/
def extTreeNineAffinePart1 : ExtTree :=
  .branch
    (.big [0, 1, 9] [1] 2 0)
    (.branch
      (.big [0, 2, 9] [1] 2 0)
      (.big [0, 1, 2, 9] [1, 2] 3 0)
      (.big [0, 1, 2, 9] [1, 2, 0, 3] 2 0)
      (.big [0, 1, 2, 9] [1, 3] 2 0)
      (.big [0, 2, 9] [2] 1 0))
    (.branch
      (.big [0, 2, 9] [1] 2 0)
      (.big [0, 1, 2, 9] [1, 2, 0, 3] 1 0)
      (.branch
        (.big [0, 2, 3, 9] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 9] [1, 2, 3, 0, 4] 1 0)
        (.branch
          (.big [0, 4, 9] [1] 2 0)
          (.big [0, 1, 4, 9] [1, 2, 0, 3] 1 0)
          (.branch
            (.big [0, 4, 5, 9] [1, 2] 3 0)
            (.big [0, 1, 4, 5, 9] [1, 2, 3, 0, 4] 1 0)
            (.branch
              (.big [5, 6, 9] [1, 2] 1 0)
              (.branch
                (.big [6, 7, 9] [1] 2 0)
                (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
                (.branch
                  (.big [6, 7, 8, 9] [1, 2] 3 0)
                  (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
                  (.big [0, 2, 4, 5, 6, 9] [4, 2, 1, 3, 0, 5] 1 0)
                  (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
                  (.big [6, 7, 8, 9] [1, 3] 2 0))
                (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
                (.big [6, 7, 9] [2] 1 0))
              (.branch
                (.big [6, 7, 9] [1, 2] 1 0)
                (.branch
                  (.big [7, 8, 9] [1] 2 0)
                  (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
                  (.big [0, 2, 4, 5, 6, 7, 9] [5, 3, 1, 4, 0, 6, 2, 1] 6 0)
                  (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
                  (.big [7, 8, 9] [2] 1 0))
                (.branch
                  (.big [7, 8, 9] [1, 2] 1 0)
                  (.big [0, 1, 2, 4, 8, 9] [1, 0, 3, 2, 5, 1, 0, 1] 4 0)
                  (.big [0, 1, 2, 3, 4, 5, 9] [2, 0, 6, 4, 5, 0, 3, 1, 2] 4 0)
                  (.big [0, 1, 2, 4, 8, 9] [3, 0, 5, 1, 2, 0, 3, 0] 4 3)
                  (.big [0, 8, 9] [2, 1] 2 0))
                (.branch
                  (.big [0, 8, 9] [0, 2, 1] 2 0)
                  (.big [0, 1, 2, 4, 5, 8, 9] [4, 2, 0, 6, 1, 3, 5, 0, 2] 5 0)
                  (.big [0, 4, 5, 6, 7, 8, 9] [6, 4, 0, 3, 1, 4, 2, 3] 5 2)
                  (.big [0, 7, 8, 9] [1, 3, 2] 3 0)
                  (.big [7, 8, 9] [0] 2 1))
                (.big [0, 7, 9] [2, 1] 2 0))
              (.branch
                (.big [0, 7, 9] [0, 2, 1] 2 0)
                (.branch
                  (.big [7, 8, 9] [1] 2 0)
                  (.big [0, 7, 8, 9] [0, 2, 3, 1] 3 0)
                  (.big [0, 2, 4, 5, 6, 9] [1, 2, 5, 0, 3, 4, 1] 4 0)
                  (.big [0, 7, 8, 9] [1, 2, 3, 1] 3 0)
                  (.big [7, 8, 9] [2] 1 0))
                (.branch
                  (.big [7, 8, 9] [1, 2] 1 0)
                  (.big [0, 4, 5, 6, 8, 9] [5, 2, 0, 3, 1, 0, 1] 4 0)
                  (.big [0, 4, 5, 6, 7, 8, 9] [2, 3, 6, 4, 0, 1, 5] 4 0)
                  (.big [0, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
                  (.big [6, 7, 8, 9] [0, 1] 3 2))
                (.big [0, 6, 7, 9] [1, 3, 2] 3 0)
                (.big [6, 7, 9] [0] 2 1))
              (.big [0, 6, 9] [2, 1] 2 0))
            (.big [0, 1, 4, 5, 9] [1, 2, 4, 0, 3] 1 0)
            (.big [0, 4, 5, 9] [1, 3] 2 0))
          (.big [0, 1, 4, 9] [1, 3, 0, 2] 1 0)
          (.big [0, 4, 9] [2] 1 0))
        (.big [0, 1, 2, 3, 9] [1, 2, 4, 0, 3] 1 0)
        (.big [0, 2, 3, 9] [1, 3] 2 0))
      (.big [0, 1, 2, 9] [1, 3, 0, 2] 1 0)
      (.big [0, 2, 9] [2] 1 0))
    (.branch
      (.big [0, 2, 9] [1] 2 0)
      (.big [0, 1, 2, 9] [2, 3] 1 0)
      (.big [0, 1, 2, 9] [2, 3, 0, 1] 2 0)
      (.big [0, 1, 2, 9] [0, 1, 2] 3 0)
      (.big [0, 2, 9] [2] 1 0))
    (.big [0, 1, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[-1]` is correct. -/
theorem check_extTreeNineAffinePart1 :
    extTreeNineAffinePart1.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [-1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, -1]`. -/
def extTreeNineAffinePart2 : ExtTree :=
  .branch
    (.big [0, 1, 4, 9] [1, 2] 3 0)
    (.big [0, 1, 2, 3, 4, 9] [1, 2, 3, 4] 5 0)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 4, 5, 9] [1, 2, 3, 4, 5] 6 0)
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 3, 4, 5, 6, 9] [5, 4, 3, 1, 0, 6, 0] 6 2)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 5, 7, 9] [2, 5, 4, 1, 3, 6, 0] 6 5)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 8, 9] [2, 3, 1, 0, 5, 0] 5 4)
            (.big [0, 1, 2, 3, 4, 7, 9] [3, 5, 1, 2, 4, 0, 6] 4 0)
            (.big [0, 1, 2, 3, 8, 9] [1, 2, 3, 5, 0] 5 4)
            (.big [3, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [1, 8, 9] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 7, 9] [2, 1, 3, 5, 0] 5 4)
            (.big [0, 1, 2, 3, 7, 9] [1, 2, 3, 5, 0] 5 4)
            (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [3, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 9] [0, 2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [1, 7, 8, 9] [0, 2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 6, 9] [1, 5, 2, 0, 3, 4] 5 0)
            (.big [3, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 6, 9] [1, 5, 2, 0, 4, 3] 5 0)
            (.big [0, 1, 2, 3, 6, 9] [1, 2, 3, 5, 0] 5 4)
            (.big [3, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [3, 6, 7, 9] [1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [3, 6, 9] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 4, 5, 9] [1, 2, 3, 4, 6] 5 0)
      (.big [3, 5, 9] [2, 1] 2 0))
    (.big [0, 1, 2, 3, 4, 9] [1, 2, 3, 5] 4 0)
    (.big [0, 1, 4, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart2 :
    extTreeNineAffinePart2.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 0]`. -/
def extTreeNineAffinePart3 : ExtTree :=
  .branch
    (.big [0, 1, 4, 9] [1, 2] 3 0)
    (.big [0, 1, 2, 4, 9] [1, 2, 3, 0, 4] 2 0)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 6, 9] [3, 2, 1, 5, 0, 5] 4 0)
            (.big [0, 1, 2, 4, 5, 9] [4, 2, 1, 3, 0, 5] 2 0)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [3, 7, 2, 1, 4, 5] 6 0)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 4, 5, 6, 9] [5, 1, 2, 0, 6, 4, 3, 0] 3 2)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 9] [5, 2, 1, 0, 6, 4, 3, 7, 2] 7 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [3, 5, 7, 1, 0, 2, 8, 4, 6, 0, 1] 4 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [4, 6, 2, 0, 1, 5, 4, 8, 0, 2, 7, 0, 4, 3, 0] 7 3)
            (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [6, 4, 2, 0, 8, 3, 1, 0, 5, 7, 2] 7 1)
            (.big [1, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [1, 8, 9] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [5, 3, 1, 4, 0, 6, 7, 2, 0, 8] 2 0)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [3, 2, 4, 5, 1, 7, 0, 6] 5 0)
            (.big [1, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [1, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 9] [0, 2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [1, 7, 8, 9] [0, 2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 9] [2, 1, 7, 0, 5, 3, 4, 6, 0] 4 2)
            (.big [1, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 9] [7, 3, 1, 4, 3, 5, 2, 0] 6 5)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [4, 1, 2, 3, 5, 0, 7, 5] 7 6)
            (.big [1, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [1, 6, 7, 9] [1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [1, 6, 9] [2, 1] 2 0))
      (.branch
        (.big [1, 6, 9] [0, 2, 1] 2 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [1, 6, 7, 9] [0, 2, 3, 1] 3 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [1, 5, 6, 7, 8, 9] [4, 5, 2, 0, 3, 5] 3 1)
            (.big [0, 1, 2, 4, 5, 7, 9] [5, 1, 3, 2, 6, 0, 4] 2 0)
            (.big [1, 6, 7, 8, 9] [4, 2, 1, 3, 0] 4 1)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [1, 6, 7, 9] [1, 2, 3, 1] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 4, 5, 6, 9] [5, 2, 1, 3, 0] 4 3)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 6, 9] [1, 5, 2, 3, 0] 4 3)
            (.big [0, 1, 4, 5, 6, 9] [2, 3, 1, 0, 5, 3] 5 4)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [3, 7, 4, 1, 5, 2] 6 0)
            (.big [1, 8, 9] [2, 1] 2 0))
          (.big [1, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
          (.big [5, 6, 7, 9] [0, 1] 3 2))
        (.big [1, 5, 6, 9] [1, 3, 2] 3 0)
        (.big [5, 6, 9] [0] 2 1))
      (.big [1, 5, 9] [2, 1] 2 0))
    (.big [0, 1, 2, 4, 9] [1, 2, 4, 0, 3] 2 0)
    (.big [0, 1, 4, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart3 :
    extTreeNineAffinePart3.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 1]`. -/
def extTreeNineAffinePart4 : ExtTree :=
  .branch
    (.big [0, 1, 4, 9] [1, 2] 3 0)
    (.big [0, 1, 2, 3, 4, 9] [1, 2, 4, 5] 3 0)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 4, 5, 9] [1, 2, 4, 5, 6] 3 0)
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 6, 9] [5, 4, 1, 2, 3, 0] 4 3)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 7, 9] [5, 4, 1, 2, 3, 0] 4 3)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 8, 9] [5, 2, 4, 1, 3, 0] 4 3)
            (.big [0, 1, 2, 3, 4, 9] [2, 5, 0, 3, 1, 4, 0] 2 1)
            (.big [0, 1, 2, 3, 8, 9] [5, 2, 3, 4, 0, 1, 5] 3 0)
            (.big [1, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 9] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 8, 9] [1, 5, 2, 0, 3, 0] 4 3)
            (.big [0, 1, 2, 3, 7, 9] [5, 4, 2, 3, 1, 0, 5] 3 0)
            (.big [1, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [1, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [3, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 4, 9] [1, 5, 2, 4, 0, 3] 4 0)
            (.big [1, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 6, 8, 9] [6, 5, 1, 2, 3, 4] 5 0)
            (.big [0, 1, 2, 3, 6, 7, 9] [2, 6, 4, 1, 5, 0, 3] 5 0)
            (.big [1, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [1, 6, 7, 9] [1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [1, 6, 9] [2, 1] 2 0))
      (.branch
        (.big [3, 6, 9] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [3, 6, 7, 9] [2, 3, 1] 3 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [3, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
            (.big [0, 1, 2, 3, 6, 9] [1, 5, 2, 0, 3, 0] 4 3)
            (.big [1, 6, 7, 8, 9] [4, 2, 1, 0, 3] 4 1)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [1, 6, 7, 9] [1, 2, 3, 1] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 4, 5, 6, 9] [5, 2, 1, 3, 0] 4 3)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 9] [6, 5, 3, 2, 1, 4] 6 0)
            (.big [0, 1, 4, 5, 6, 7, 9] [3, 6, 1, 2, 4, 0] 5 4)
            (.big [0, 1, 3, 4, 5, 8, 9] [6, 2, 4, 1, 3, 5] 6 0)
            (.big [1, 8, 9] [2, 1] 2 0))
          (.big [1, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
          (.big [5, 6, 7, 9] [0, 1] 3 2))
        (.big [1, 5, 6, 9] [1, 3, 2] 3 0)
        (.big [5, 6, 9] [0] 2 1))
      (.big [1, 5, 9] [2, 1] 2 0))
    (.big [0, 1, 2, 3, 4, 9] [1, 2, 0, 3, 4] 5 0)
    (.big [0, 1, 4, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart4 :
    extTreeNineAffinePart4.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0]`. -/
def extTreeNineAffinePart5 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1, 2] 1 0)
    extTreeNineAffinePart2
    extTreeNineAffinePart3
    extTreeNineAffinePart4
    (.big [1, 3, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0]` is correct. -/
theorem check_extTreeNineAffinePart5 :
    extTreeNineAffinePart5.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart2
    check_extTreeNineAffinePart3
    check_extTreeNineAffinePart4
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, -1, 1]`. -/
def extTreeNineAffinePart6 : ExtTree :=
  .branch
    (.big [1, 3, 9] [0, 2, 1] 2 0)
    (.branch
      (.big [0, 1, 4, 9] [1, 2] 3 0)
      (.big [0, 1, 2, 4, 9] [1, 3, 4] 2 0)
      (.big [0, 1, 2, 4, 9] [1, 3, 4, 0, 2] 3 0)
      (.big [0, 1, 2, 4, 9] [0, 2, 3, 4] 1 0)
      (.big [0, 1, 4, 9] [1, 3] 2 0))
    (.big [0, 1, 2, 3, 9] [1, 4, 2, 0] 3 2)
    (.big [0, 1, 2, 3, 9] [1, 2, 4] 3 0)
    (.big [2, 3, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, -1, 1]` is correct. -/
theorem check_extTreeNineAffinePart6 :
    extTreeNineAffinePart6.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1]`. -/
def extTreeNineAffinePart7 : ExtTree :=
  .branch
    (.big [0, 1, 2, 9] [1, 2] 3 0)
    (.branch
      (.big [2, 3, 9] [1] 2 0)
      (.big [0, 1, 2, 3, 9] [1, 2, 3] 4 0)
      (.big [0, 1, 2, 3, 9] [1, 2, 3, 0, 4] 3 0)
      (.big [0, 1, 2, 3, 9] [1, 2, 4] 3 0)
      (.big [2, 3, 9] [2] 1 0))
    extTreeNineAffinePart5
    extTreeNineAffinePart6
    (.big [0, 1, 2, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1]` is correct. -/
theorem check_extTreeNineAffinePart7 :
    extTreeNineAffinePart7.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineAffinePart5
    check_extTreeNineAffinePart6
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeNineAffinePart8 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1] 2 0)
    (.big [0, 2, 3, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 2, 4, 9] [1, 2] 3 0)
      (.big [0, 1, 2, 4, 9] [1, 2, 3, 0, 4] 1 0)
      (.branch
        (.big [4, 5, 9] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 9] [1] 2 0)
          (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [5, 6, 7, 9] [1, 2] 3 0)
            (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 2, 4, 5, 6, 9] [1, 3, 5, 0, 2, 5] 4 2)
              (.big [0, 2, 4, 5, 6, 9] [3, 1, 2, 4, 0, 5] 4 0)
              (.big [0, 2, 4, 5, 8, 9] [3, 1, 2, 5, 0] 5 4)
              (.big [5, 8, 9] [2, 1] 2 0))
            (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
            (.big [5, 6, 7, 9] [1, 3] 2 0))
          (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
          (.big [5, 6, 9] [2] 1 0))
        (.branch
          (.big [5, 6, 9] [1, 2] 1 0)
          (.branch
            (.big [6, 7, 9] [1] 2 0)
            (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
            (.branch
              (.big [6, 7, 8, 9] [1, 2] 3 0)
              (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
              (.big [0, 2, 4, 5, 6, 7, 9] [4, 1, 2, 6, 0, 3, 6] 5 3)
              (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
              (.big [6, 7, 8, 9] [1, 3] 2 0))
            (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
            (.big [6, 7, 9] [2] 1 0))
          (.branch
            (.big [6, 7, 9] [1, 2] 1 0)
            (.branch
              (.big [7, 8, 9] [1] 2 0)
              (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
              (.big [0, 1, 2, 4, 5, 6, 7, 9] [6, 2, 4, 5, 1, 3, 0, 7] 1 0)
              (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
              (.big [7, 8, 9] [2] 1 0))
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [1, 4, 6, 5, 2, 7, 0, 8, 3, 0] 3 2)
              (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 5, 3, 4, 0, 7, 9, 1, 6, 8, 3, 0] 8 3)
              (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [1, 8, 4, 2, 0, 6, 5, 3, 0, 7] 3 2)
              (.big [2, 8, 9] [2, 1] 2 0))
            (.branch
              (.big [2, 8, 9] [0, 2, 1] 2 0)
              (.big [0, 1, 2, 4, 5, 6, 7, 9] [2, 3, 0, 5, 4, 1, 0, 6, 7, 4] 7 3)
              (.big [0, 2, 4, 5, 6, 7, 8, 9] [5, 1, 2, 4, 7, 3, 0, 6, 0] 6 5)
              (.big [2, 7, 8, 9] [1, 3, 2] 3 0)
              (.big [7, 8, 9] [0] 2 1))
            (.big [2, 7, 9] [2, 1] 2 0))
          (.branch
            (.big [2, 7, 9] [0, 2, 1] 2 0)
            (.branch
              (.big [7, 8, 9] [1] 2 0)
              (.big [2, 7, 8, 9] [0, 2, 3, 1] 3 0)
              (.big [0, 1, 2, 4, 5, 6, 9] [2, 1, 6, 4, 3, 0, 5] 1 0)
              (.big [2, 7, 8, 9] [1, 2, 3, 1] 3 0)
              (.big [7, 8, 9] [2] 1 0))
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 2, 4, 5, 6, 7, 9] [6, 3, 1, 4, 0, 2, 4] 5 2)
              (.big [0, 2, 4, 5, 6, 7, 8, 9] [2, 6, 3, 4, 1, 0, 7, 4] 7 5)
              (.big [2, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
              (.big [6, 7, 8, 9] [0, 1] 3 2))
            (.big [2, 6, 7, 9] [1, 3, 2] 3 0)
            (.big [6, 7, 9] [0] 2 1))
          (.big [2, 6, 9] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 9] [0, 2, 1] 2 0)
          (.branch
            (.big [6, 7, 9] [1] 2 0)
            (.big [2, 6, 7, 9] [0, 2, 3, 1] 3 0)
            (.branch
              (.big [6, 7, 8, 9] [1, 2] 3 0)
              (.big [2, 6, 7, 8, 9] [0, 2, 3, 4, 1] 4 0)
              (.big [0, 1, 2, 3, 4, 5, 9] [2, 4, 3, 0, 6, 1, 5] 3 0)
              (.big [2, 6, 7, 8, 9] [4, 0, 2, 1, 3] 4 1)
              (.big [6, 7, 8, 9] [1, 3] 2 0))
            (.big [2, 6, 7, 9] [1, 2, 3, 1] 3 0)
            (.big [6, 7, 9] [2] 1 0))
          (.branch
            (.big [6, 7, 9] [1, 2] 1 0)
            (.branch
              (.big [7, 8, 9] [1] 2 0)
              (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
              (.big [0, 2, 4, 5, 6, 9] [5, 1, 3, 0, 2, 3] 4 2)
              (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
              (.big [7, 8, 9] [2] 1 0))
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 2, 4, 5, 6, 9] [5, 1, 2, 3, 0] 4 3)
              (.big [0, 2, 4, 5, 6, 9] [2, 3, 1, 0, 4, 5] 3 0)
              (.big [0, 2, 4, 5, 6, 9] [5, 1, 2, 3, 0] 4 3)
              (.big [2, 8, 9] [2, 1] 2 0))
            (.big [2, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
            (.big [5, 6, 7, 9] [0, 1] 3 2))
          (.big [2, 5, 6, 9] [1, 3, 2] 3 0)
          (.big [5, 6, 9] [0] 2 1))
        (.big [2, 5, 9] [2, 1] 2 0))
      (.big [0, 1, 2, 4, 9] [1, 2, 4, 0, 3] 1 0)
      (.big [0, 2, 4, 9] [1, 3] 2 0))
    (.big [0, 2, 3, 9] [3, 1, 2] 1 0)
    (.big [2, 3, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart8 :
    extTreeNineAffinePart8.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1, -1]`. -/
def extTreeNineAffinePart9 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [0, 4, 5, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.big [0, 4, 5, 6, 9] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [1, 4, 5, 3, 2, 1] 2 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 9] [3, 1, 2, 5, 0, 5] 4 0)
          (.big [0, 2, 3, 4, 5, 6, 9] [2, 5, 3, 1, 6, 0, 6] 4 0)
          (.big [0, 2, 3, 4, 8, 9] [3, 5, 1, 2, 0, 4] 5 0)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 8, 9] [0, 2, 1] 2 0)
          (.big [0, 2, 3, 4, 7, 9] [1, 2, 3, 5, 0] 5 4)
          (.big [4, 5, 6, 7, 8, 9] [5, 2, 1, 3, 0] 4 3)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.big [0, 4, 5, 6, 9] [2, 4, 1, 3] 1 0)
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.big [0, 4, 5, 9] [3, 1, 2] 1 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1, -1]` is correct. -/
theorem check_extTreeNineAffinePart9 :
    extTreeNineAffinePart9.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, -1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1, 0]`. -/
def extTreeNineAffinePart10 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [4, 5, 6, 7, 8, 9] [2, 4, 1, 5, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 9] [5, 1, 2, 3, 0, 4, 7, 3, 1] 7 6)
          (.big [4, 5, 6, 7, 8, 9] [5, 1, 3, 4, 0, 2] 4 1)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [5, 2, 3, 1, 6, 4, 7, 0] 7 5)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [6, 3, 1, 5, 2, 7, 4, 0, 8, 0] 8 7)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [3, 8, 5, 7, 1, 4, 0, 2, 4, 6, 9, 1] 9 4)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 2, 0, 6, 7, 5, 8, 2, 9, 1, 3, 0, 2, 4, 9, 7, 0, 1, 0] 6 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [9, 2, 4, 0, 7, 6, 3, 1, 8, 0, 5, 3] 5 2)
          (.big [3, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 8, 9] [0, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [1, 0, 6, 3, 4, 2, 8, 0, 5, 1, 7] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [6, 8, 1, 5, 3, 6, 4, 7, 0, 2, 7] 6 2)
          (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [3, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [3, 7, 9] [0, 2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [3, 7, 8, 9] [0, 2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 9] [5, 3, 7, 6, 0, 4, 1, 2, 0, 5, 6] 1 0)
          (.big [3, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [2, 7, 3, 4, 5, 2, 1, 0, 6] 5 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [4, 3, 5, 1, 0, 7, 6, 2, 0] 5 2)
          (.big [3, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [3, 6, 7, 9] [1, 3, 2] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [3, 6, 9] [2, 1] 2 0))
    (.branch
      (.big [3, 6, 9] [0, 2, 1] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [3, 6, 7, 9] [0, 2, 3, 1] 3 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [3, 4, 6, 7, 8, 9] [1, 3, 4, 2, 5, 2] 5 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 9] [6, 4, 3, 0, 7, 5, 2, 0, 2] 1 0)
          (.big [2, 3, 6, 7, 8, 9] [5, 3, 0, 1, 2, 4] 5 2)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [3, 6, 7, 9] [1, 2, 3, 1] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 9] [6, 3, 4, 1, 0, 2, 4] 5 2)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 9] [6, 3, 1, 4, 0, 5, 2] 4 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [5, 3, 4, 1, 2, 0, 6, 7] 4 0)
          (.big [3, 5, 6, 7, 8, 9] [1, 5, 2, 3, 4, 0] 5 4)
          (.big [3, 8, 9] [2, 1] 2 0))
        (.big [3, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
        (.big [5, 6, 7, 9] [0, 1] 3 2))
      (.big [3, 5, 6, 9] [1, 3, 2] 3 0)
      (.big [5, 6, 9] [0] 2 1))
    (.big [3, 5, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1, 0]` is correct. -/
theorem check_extTreeNineAffinePart10 :
    extTreeNineAffinePart10.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, -1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1, 1]`. -/
def extTreeNineAffinePart11 : ExtTree :=
  .branch
    (.big [3, 5, 9] [0, 2, 1] 2 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [3, 5, 6, 9] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [5, 6, 7, 8, 9] [1, 2, 3] 4 0)
          (.big [3, 5, 6, 7, 9] [0, 3, 2, 4, 1] 4 0)
          (.big [5, 6, 7, 8, 9] [1, 2, 4] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 9] [3, 5, 2, 4, 0, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 9] [3, 5, 1, 0, 4, 6, 2, 0] 2 1)
          (.big [0, 2, 3, 4, 8, 9] [5, 1, 2, 3, 0, 3] 4 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [3, 5, 6, 7, 9] [4, 2, 1, 0, 3] 4 1)
          (.big [5, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
          (.big [5, 6, 7, 8, 9] [1, 2, 4] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [3, 5, 6, 9] [1, 2, 3, 1] 3 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 2, 3, 4, 5, 7, 9] [6, 5, 1, 2, 3, 0] 4 3)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 9] [2, 5, 1, 3, 0] 4 3)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 9] [5, 3, 1, 0, 4, 2] 3 0)
          (.big [0, 2, 3, 4, 5, 9] [5, 3, 1, 0, 2, 3] 4 2)
          (.big [0, 2, 3, 4, 5, 9] [1, 5, 2, 3, 0] 4 3)
          (.big [3, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 5, 9] [1, 5, 2, 3, 0] 4 3)
          (.big [0, 2, 3, 4, 5, 9] [5, 1, 2, 3, 0] 4 3)
          (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [3, 7, 9] [2, 1] 2 0))
      (.big [3, 4, 5, 6, 9] [1, 2, 4, 3] 4 0)
      (.big [4, 5, 6, 9] [0, 1] 3 2))
    (.big [3, 4, 5, 9] [1, 3, 2] 3 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1, 1]` is correct. -/
theorem check_extTreeNineAffinePart11 :
    extTreeNineAffinePart11.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeNineAffinePart12 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    extTreeNineAffinePart9
    extTreeNineAffinePart10
    extTreeNineAffinePart11
    (.big [3, 4, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart12 :
    extTreeNineAffinePart12.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart9
    check_extTreeNineAffinePart10
    check_extTreeNineAffinePart11
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]`. -/
def extTreeNineAffinePart13 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [0, 4, 5, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.big [0, 4, 5, 6, 9] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [4, 1, 2, 3, 5, 0] 5 1)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 4, 5, 6, 7, 8, 9] [1, 5, 2, 4, 3, 6, 0] 6 1)
          (.big [0, 1, 2, 4, 5, 6, 8, 9] [3, 7, 0, 5, 4, 1, 2, 7, 0, 6, 7] 5 0)
          (.big [0, 1, 2, 4, 5, 8, 9] [3, 2, 0, 1, 4, 6, 0, 2, 0] 5 2)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [0, 2, 1] 2 0)
          (.big [0, 4, 5, 6, 7, 9] [1, 3, 5, 2, 4, 0, 4] 1 0)
          (.big [0, 4, 5, 6, 7, 8, 9] [3, 4, 2, 6, 1, 5] 1 0)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.big [0, 4, 5, 6, 9] [2, 4, 1, 3] 1 0)
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.big [0, 4, 5, 9] [3, 1, 2] 1 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart13 :
    extTreeNineAffinePart13.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, -1]`. -/
def extTreeNineAffinePart14 : ExtTree :=
  .branch
    (.big [5, 6, 9] [1] 2 0)
    (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [5, 6, 7, 9] [1, 2] 3 0)
      (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 4, 5, 6, 7, 8, 9] [2, 5, 4, 3, 1, 6] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [5, 6, 4, 1, 0, 7, 2, 8, 3, 1, 0] 3 1)
        (.big [0, 4, 5, 6, 7, 8, 9] [2, 4, 3, 6, 1, 5] 1 0)
        (.big [5, 8, 9] [2, 1] 2 0))
      (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
      (.big [5, 6, 7, 9] [1, 3] 2 0))
    (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
    (.big [5, 6, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart14 :
    extTreeNineAffinePart14.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0]`. -/
def extTreeNineAffinePart15 : ExtTree :=
  .branch
    (.big [5, 6, 9] [1, 2] 1 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 7, 5, 2, 1, 0, 4, 1, 9, 8, 1, 7, 2, 3] 8 1)
        (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 4, 2, 3, 0, 5, 8, 6, 3, 8, 1, 2, 0, 9, 6, 0, 1] 9 2)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 7, 4, 2, 1, 0, 5, 0, 8, 2, 7, 6, 1, 0, 2, 3, 7, 1, 9, 0, 5, 7, 0, 4, 5, 8, 2, 4] 7 2)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 5, 2, 0, 4, 6, 1, 0, 1, 3, 1, 4, 5, 2, 7, 0, 1, 8, 4, 0, 9] 8 4)
        (.big [7, 8, 9] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 2, 0, 8, 6, 4, 1, 7, 0, 9, 5, 8, 2, 4, 2] 4 3)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 2, 4, 0, 5, 6, 1, 4, 7, 2, 0, 7, 3, 8, 9, 1, 6, 2, 5, 1, 2, 0] 6 5)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 3, 5, 3, 2, 4, 0, 9, 0, 6, 0, 7, 8, 3, 1, 6, 2, 0] 8 6)
        (.big [6, 7, 8, 9] [1, 0, 2, 3] 2 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [6, 7, 9] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [7, 8, 9] [1] 2 0)
        (.big [7, 8, 9] [1, 0, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 2, 0, 8, 4, 1, 6, 0, 7, 4, 3, 9, 6, 4, 2, 7] 9 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 2, 0, 4, 1, 6, 0, 7, 2, 4, 7, 4, 3, 5, 7, 0, 4, 9, 0, 8, 2, 1, 9, 7, 0] 9 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 9, 4, 0, 8, 3, 4, 6, 5, 0, 9, 1, 7, 8, 5, 2, 5] 4 2)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 2, 4, 0, 5, 0, 6, 9, 4, 8, 1, 0, 2, 8, 3, 7, 1] 7 5)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 2, 4, 0, 1, 5, 7, 0, 6, 2, 9, 3, 0, 8] 3 0)
        (.big [5, 6, 7, 8, 9] [2, 1, 4, 3, 4] 3 0)
        (.big [6, 7, 8, 9] [0, 1] 3 2))
      (.big [5, 6, 7, 9] [1, 0, 2, 3] 2 0)
      (.big [6, 7, 9] [0] 2 1))
    (.big [5, 6, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart15 :
    extTreeNineAffinePart15.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 1]`. -/
def extTreeNineAffinePart16 : ExtTree :=
  .branch
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [6, 7, 9] [1] 2 0)
      (.big [6, 7, 9] [1, 0, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [6, 7, 8, 9] [1, 2, 0, 3] 2 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 2, 0, 8, 5, 7, 6, 9, 3, 1, 0, 5, 2] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 2, 4, 0, 6, 5, 1, 8, 0, 6, 0, 8, 7, 2, 3, 1, 8, 0, 2, 7, 6, 0, 7, 4, 9, 5, 7, 2] 7 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 4, 0, 7, 5, 1, 3, 8, 9, 2, 0, 7, 6, 1, 8, 4, 2] 8 6)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.branch
        (.big [5, 8, 9] [2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [4, 1, 0, 2, 5, 6, 0, 8, 7, 1, 0, 3, 7] 3 2)
        (.big [6, 7, 8, 9] [3, 1, 0] 2 1)
        (.big [6, 7, 8, 9] [1, 3] 2 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [1, 0, 7, 4, 2, 5, 7, 3, 1, 6, 0, 8, 3, 6, 5, 4] 8 6)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 4, 5, 6, 7, 9] [4, 1, 7, 0, 3, 2, 0, 1, 5, 4, 0, 5] 6 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 9] [3, 4, 5, 0, 6, 7, 2, 1, 5, 3, 0] 5 2)
        (.big [3, 4, 5, 6, 7, 8, 9] [2, 0, 4, 3, 1, 6, 5] 6 3)
        (.big [5, 6, 7, 8, 9] [0, 1, 2] 4 3))
      (.branch
        (.big [5, 8, 9] [2, 1] 2 0)
        (.big [4, 5, 6, 7, 9] [1, 2, 0, 3, 4] 3 0)
        (.big [5, 6, 7, 8, 9] [0, 1, 2, 4] 3 2)
        (.big [5, 6, 7, 8, 9] [0, 1, 2] 4 3)
        (.big [7, 8, 9] [0] 2 1))
      (.big [5, 6, 7, 9] [0, 1] 3 2))
    (.big [4, 5, 6, 9] [1, 0, 2, 3] 2 0)
    (.big [5, 6, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart16 :
    extTreeNineAffinePart16.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]`. -/
def extTreeNineAffinePart17 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    extTreeNineAffinePart14
    extTreeNineAffinePart15
    extTreeNineAffinePart16
    (.big [4, 5, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart17 :
    extTreeNineAffinePart17.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart14
    check_extTreeNineAffinePart15
    check_extTreeNineAffinePart16
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]`. -/
def extTreeNineAffinePart18 : ExtTree :=
  .branch
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [5, 6, 9] [1] 2 0)
      (.big [5, 6, 9] [1, 0, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [5, 6, 7, 9] [1, 2, 0, 3] 2 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [5, 6, 7, 8, 9] [1, 2, 3] 4 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4, 0] 4 2)
          (.big [5, 6, 7, 8, 9] [1, 2, 4] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [9, 1, 0, 5, 7, 4, 8, 6, 2, 9, 0, 1, 0] 3 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 0, 6, 7, 4, 1, 8, 3, 7, 0, 3, 9, 5, 2, 8, 4, 6, 5, 0, 3, 7, 6, 1, 4, 9, 6, 5] 4 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [9, 8, 5, 2, 4, 0, 9, 1, 3, 6, 7, 8, 0, 2] 3 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [2, 0, 1, 4, 6, 0, 5, 8, 3, 0, 1, 7, 2, 0] 3 2)
          (.big [5, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
          (.big [5, 6, 7, 8, 9] [1, 2, 4] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [2, 4, 0, 5, 8, 7, 6, 1, 2, 4, 0, 8, 3, 5, 1] 5 4)
          (.big [5, 6, 8, 9] [1, 0, 3, 1] 3 2)
          (.big [7, 8, 9] [2] 1 0))
        (.big [5, 6, 7, 9] [3, 1, 0] 2 1)
        (.big [5, 6, 7, 9] [1, 3] 2 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 8, 9] [6, 4, 0, 5, 7, 2, 1, 4, 3, 0, 4] 7 0)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 9] [6, 4, 0, 2, 5, 7, 1, 4, 0, 3, 4] 7 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 5, 8, 9] [3, 0, 4, 1, 6, 2, 3, 5, 0] 6 3)
          (.big [0, 1, 2, 3, 4, 5, 7, 9] [4, 0, 5, 6, 7, 2, 1, 3, 4, 0] 4 3)
          (.big [0, 4, 5, 6, 7, 8, 9] [1, 4, 0, 2, 3, 6, 5] 6 1)
          (.big [4, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 4, 5, 6, 7, 9] [1, 3, 5, 0, 2, 4, 1] 5 4)
          (.big [0, 4, 5, 6, 7, 8, 9] [4, 1, 0, 2, 6, 3, 4] 5 3)
          (.big [4, 5, 6, 7, 8, 9] [0, 1, 2, 3] 5 4)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 5, 6, 7, 9] [0, 1, 2] 4 3))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 4, 5, 6, 9] [1, 0, 2, 4, 3] 4 1)
          (.big [4, 7, 8, 9] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [4, 5, 6, 7, 9] [0, 1, 2, 4] 3 2)
        (.big [4, 5, 6, 7, 9] [0, 1, 2] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [4, 5, 6, 9] [0, 1] 3 2))
    (.big [0, 4, 5, 9] [1, 0, 2, 3] 2 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart18 :
    extTreeNineAffinePart18.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeNineAffinePart19 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    extTreeNineAffinePart13
    extTreeNineAffinePart17
    extTreeNineAffinePart18
    (.big [0, 4, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart19 :
    extTreeNineAffinePart19.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart13
    check_extTreeNineAffinePart17
    check_extTreeNineAffinePart18
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]`. -/
def extTreeNineAffinePart20 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [0, 4, 5, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.big [0, 4, 5, 6, 9] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [4, 2, 1, 5, 3, 0] 5 1)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 8, 9] [5, 3, 4, 1, 2, 0] 4 2)
          (.big [0, 2, 3, 4, 5, 9] [3, 4, 5, 1, 0, 2] 4 0)
          (.big [0, 2, 3, 4, 8, 9] [3, 1, 2, 0, 5, 2] 5 4)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 7, 9] [5, 3, 1, 2, 0, 2] 4 0)
          (.big [0, 4, 5, 6, 7, 9] [3, 5, 2, 1, 4] 1 0)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.big [0, 4, 5, 6, 9] [2, 4, 1, 3] 1 0)
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.big [0, 4, 5, 9] [3, 1, 2] 1 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]` is correct. -/
theorem check_extTreeNineAffinePart20 :
    extTreeNineAffinePart20.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]`. -/
def extTreeNineAffinePart21 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [3, 5, 6, 7, 8, 9] [5, 2, 3, 1, 4, 0] 5 1)
          (.big [0, 2, 3, 4, 5, 6, 9] [4, 6, 3, 1, 0, 5, 2, 0] 2 1)
          (.big [0, 4, 5, 6, 7, 8, 9] [2, 6, 4, 3, 1, 5] 1 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [7, 5, 3, 1, 4, 6, 0, 2] 6 0)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [6, 3, 5, 8, 4, 1, 2, 0, 2] 7 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 9, 2, 0, 7, 3, 8, 6, 1, 4, 0] 4 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [1, 0, 5, 3, 2, 4, 7, 6, 1, 3, 8, 0, 4, 2, 9, 3, 1, 7, 4, 0, 4] 8 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 2, 3, 0, 7, 5, 3, 8, 6, 1, 9, 3, 8] 3 1)
          (.big [3, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [3, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [4, 6, 8, 5, 2, 7, 3, 8, 0, 8] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [6, 4, 1, 2, 5, 0, 8, 3, 2, 7, 6] 8 2)
          (.big [3, 7, 8, 9] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [3, 7, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [3, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 9] [2, 5, 0, 3, 4, 0, 6, 1, 7, 4] 7 0)
          (.big [3, 7, 8, 9] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [4, 3, 5, 1, 0, 7, 2, 5, 2] 6 5)
          (.big [0, 2, 3, 4, 5, 6, 7, 9] [5, 1, 3, 7, 2, 4, 6, 0, 7, 5] 6 0)
          (.big [3, 6, 7, 8, 9] [2, 1, 0, 4, 3] 4 0)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [3, 6, 7, 9] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [3, 6, 9] [0, 2, 1] 2 0))
    (.branch
      (.big [3, 6, 9] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [3, 6, 7, 9] [2, 3, 1] 3 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [3, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 9] [4, 5, 2, 7, 0, 6, 3, 5, 3] 5 1)
          (.big [3, 6, 7, 8, 9] [2, 4, 0, 3, 1] 4 3)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [3, 6, 7, 9] [2, 1, 3, 2] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 7, 9] [6, 3, 1, 4, 0, 5, 6, 2] 4 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 8, 9] [6, 2, 4, 3, 5, 1, 6, 0] 6 5)
          (.big [0, 2, 3, 4, 5, 6, 9] [3, 4, 1, 0, 2, 4, 5, 6] 2 0)
          (.big [4, 5, 6, 7, 8, 9] [3, 1, 2, 5, 4, 5] 4 0)
          (.big [3, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [5, 8, 9] [2, 1] 2 0)
          (.big [4, 5, 6, 7, 9] [1, 4, 3, 2, 4] 2 0)
          (.big [5, 6, 7, 8, 9] [0, 1, 2, 4] 3 2)
          (.big [5, 6, 7, 8, 9] [0, 1, 2] 4 3)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 6, 7, 9] [0, 1] 3 2))
      (.big [3, 5, 6, 9] [0, 1, 3, 2] 3 0)
      (.big [5, 6, 9] [0] 2 1))
    (.big [3, 5, 9] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]` is correct. -/
theorem check_extTreeNineAffinePart21 :
    extTreeNineAffinePart21.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 1]`. -/
def extTreeNineAffinePart22 : ExtTree :=
  .branch
    (.big [3, 5, 9] [2, 1] 2 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [3, 5, 6, 9] [2, 3, 1] 3 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [3, 5, 6, 7, 9] [2, 3, 4, 1] 4 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [2, 3, 5, 6, 7, 8, 9] [6, 0, 5, 4, 3, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 9] [5, 4, 6, 2, 0, 3, 4, 3] 4 1)
          (.big [3, 5, 6, 7, 8, 9] [5, 3, 4, 0, 2, 1, 5] 4 1)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [3, 5, 6, 7, 9] [4, 2, 3, 1, 3] 1 0)
          (.big [5, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
          (.big [5, 6, 7, 8, 9] [1, 2, 4] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [3, 5, 6, 9] [2, 1, 3, 2] 3 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 2, 3, 4, 6, 9] [5, 1, 3, 2, 0, 4, 5] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 7, 9] [3, 5, 0, 1, 3, 4, 2] 5 3)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 8, 9] [1, 5, 3, 2, 0, 4, 5] 3 0)
          (.big [0, 2, 3, 4, 5, 9] [1, 3, 0, 4, 2, 5, 0] 5 3)
          (.big [0, 2, 3, 4, 5, 9] [3, 4, 1, 0, 5, 4, 2] 4 3)
          (.big [3, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 5, 8, 9] [3, 6, 0, 1, 3, 4, 2] 5 3)
          (.big [4, 5, 6, 7, 8, 9] [0, 2, 3, 5, 1, 3] 4 1)
          (.big [3, 7, 8, 9] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [3, 7, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 4, 5, 6, 9] [1, 2, 4, 0, 3] 4 2)
          (.big [4, 7, 8, 9] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [4, 5, 6, 7, 9] [0, 1, 2, 4] 3 2)
        (.big [4, 5, 6, 7, 9] [0, 1, 2] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [4, 5, 6, 9] [0, 1] 3 2))
    (.big [3, 4, 5, 9] [0, 1, 3, 2] 3 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 1]` is correct. -/
theorem check_extTreeNineAffinePart22 :
    extTreeNineAffinePart22.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeNineAffinePart23 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    extTreeNineAffinePart20
    extTreeNineAffinePart21
    extTreeNineAffinePart22
    (.big [0, 4, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart23 :
    extTreeNineAffinePart23.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart20
    check_extTreeNineAffinePart21
    check_extTreeNineAffinePart22
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeNineAffinePart24 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1, 2] 1 0)
    extTreeNineAffinePart12
    extTreeNineAffinePart19
    extTreeNineAffinePart23
    (.big [2, 3, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart24 :
    extTreeNineAffinePart24.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart12
    check_extTreeNineAffinePart19
    check_extTreeNineAffinePart23
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -2]`. -/
def extTreeNineAffinePart25 : ExtTree :=
  .branch
    (.big [3, 4, 9] [0, 2] 1 0)
    (.big [3, 4, 9] [0, 2, 0] 2 1)
    (.branch
      (.big [3, 5, 9] [0, 2] 1 0)
      (.big [3, 5, 9] [0, 2, 0] 2 1)
      (.branch
        (.big [3, 6, 9] [0, 2] 1 0)
        (.big [3, 6, 9] [0, 2, 0] 2 1)
        (.branch
          (.big [3, 7, 9] [0, 2] 1 0)
          (.big [3, 7, 9] [0, 2, 0] 2 1)
          (.branch
            (.big [3, 8, 9] [0, 2] 1 0)
            (.big [3, 8, 9] [0, 2, 0] 2 1)
            (.big [0, 1, 2, 3, 4, 5, 7, 9] [4, 6, 0, 2, 3, 5, 7, 0, 3, 1, 4, 5] 4 0)
            (.big [3, 8, 9] [2, 0] 2 1)
            (.big [3, 8, 9] [2] 1 0))
          (.big [3, 7, 9] [2, 0] 2 1)
          (.big [3, 7, 9] [2] 1 0))
        (.big [3, 6, 9] [2, 0] 2 1)
        (.big [3, 6, 9] [2] 1 0))
      (.big [3, 5, 9] [2, 0] 2 1)
      (.big [3, 5, 9] [2] 1 0))
    (.big [3, 4, 9] [2, 0] 2 1)
    (.big [3, 4, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -2]` is correct. -/
theorem check_extTreeNineAffinePart25 :
    extTreeNineAffinePart25.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 1, -2] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1, 0]`. -/
def extTreeNineAffinePart26 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 4, 5, 6, 7, 8, 9] [3, 6, 7, 2, 5, 4] 1 0)
          (.big [0, 2, 4, 5, 6, 9] [5, 3, 2, 4, 1, 0] 2 1)
          (.big [0, 4, 5, 6, 7, 8, 9] [2, 4, 6, 3, 1, 5] 1 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 4, 5, 6, 9] [5, 3, 4, 1, 6, 0, 2] 1 0)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 4, 7, 2, 1, 0, 1] 6 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [6, 4, 1, 0, 7, 5, 2, 8, 3, 0] 3 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 1, 0, 2, 5, 7, 6, 9, 1, 4, 8, 7, 0, 5, 2, 3, 1, 5] 6 1)
          (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [4, 1, 0, 6, 5, 3, 2, 7, 1, 8, 0, 7] 3 0)
          (.big [3, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [2, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 4, 5, 6, 7, 9] [4, 0, 2, 0, 5, 1, 3, 7, 0, 6] 1 0)
          (.big [0, 2, 4, 5, 6, 7, 8, 9] [5, 1, 2, 4, 0, 7, 3, 1, 6, 1] 6 5)
          (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [3, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [2, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 4, 5, 6, 7, 9] [2, 7, 0, 6, 4, 3, 5, 2, 5] 2 1)
          (.big [3, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 4, 5, 6, 8, 9] [6, 2, 3, 1, 4, 0, 6, 0] 6 5)
          (.big [0, 2, 4, 5, 6, 7, 8, 9] [4, 2, 1, 0, 3, 7, 5, 1] 6 5)
          (.big [3, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [3, 6, 7, 9] [1, 3, 2] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [3, 6, 9] [2, 1] 2 0))
    (.branch
      (.big [2, 6, 9] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [2, 6, 7, 9] [2, 3, 1] 3 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [2, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 4, 5, 7, 9] [3, 5, 0, 2, 1, 4, 0, 6] 1 0)
          (.big [2, 6, 7, 8, 9] [2, 4, 3, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [3, 6, 7, 9] [1, 2, 3, 1] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 4, 5, 7, 9] [5, 1, 3, 4, 2, 0, 5] 1 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 4, 5, 6, 9] [1, 5, 3, 0, 2, 1, 4] 3 1)
          (.big [0, 2, 4, 5, 6, 9] [2, 3, 0, 4, 5, 1, 3] 1 0)
          (.big [2, 4, 5, 6, 7, 8, 9] [2, 4, 6, 1, 0, 3, 5] 6 2)
          (.big [3, 8, 9] [2, 1] 2 0))
        (.big [3, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
        (.big [5, 6, 7, 9] [0, 1] 3 2))
      (.big [3, 5, 6, 9] [1, 3, 2] 3 0)
      (.big [5, 6, 9] [0] 2 1))
    (.big [3, 5, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1, 0]` is correct. -/
theorem check_extTreeNineAffinePart26 :
    extTreeNineAffinePart26.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 1, -1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1, 1]`. -/
def extTreeNineAffinePart27 : ExtTree :=
  .branch
    (.big [2, 5, 9] [2, 1] 2 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [2, 5, 6, 9] [2, 3, 1] 3 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [2, 5, 6, 7, 9] [2, 3, 4, 1] 4 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 4, 8, 9] [0, 1, 2, 4, 0] 4 3)
          (.big [0, 1, 2, 4, 6, 9] [4, 2, 0, 5, 3, 2, 1] 3 0)
          (.big [3, 5, 6, 7, 8, 9] [5, 2, 3, 1, 4, 1] 4 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 4, 8, 9] [0, 1, 2, 4, 0] 4 3)
          (.big [5, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
          (.big [5, 6, 7, 8, 9] [1, 2, 4] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [3, 5, 6, 9] [1, 2, 3, 1] 3 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.big [0, 2, 4, 6, 9] [0, 1, 2, 4, 0] 4 3)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 4, 7, 9] [0, 1, 2, 4, 0] 4 3)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 4, 8, 9] [0, 1, 2, 4, 0] 4 3)
          (.big [0, 2, 4, 5, 9] [2, 0, 4, 3, 1, 2] 4 1)
          (.big [0, 2, 4, 5, 9] [2, 4, 0, 3, 1, 2] 4 1)
          (.big [3, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 4, 8, 9] [0, 1, 2, 4, 0] 4 3)
          (.big [0, 2, 4, 5, 9] [1, 0, 4, 2, 1] 3 2)
          (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [3, 7, 9] [2, 1] 2 0))
      (.big [3, 4, 5, 6, 9] [1, 2, 4, 3] 4 0)
      (.big [4, 5, 6, 9] [0, 1] 3 2))
    (.big [3, 4, 5, 9] [1, 3, 2] 3 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1, 1]` is correct. -/
theorem check_extTreeNineAffinePart27 :
    extTreeNineAffinePart27.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 1, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]`. -/
def extTreeNineAffinePart28 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    (.big [0, 1, 2, 4, 9] [1, 3, 4, 0, 2] 1 0)
    extTreeNineAffinePart26
    extTreeNineAffinePart27
    (.big [3, 4, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]` is correct. -/
theorem check_extTreeNineAffinePart28 :
    extTreeNineAffinePart28.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 1, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineAffinePart26
    check_extTreeNineAffinePart27
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]`. -/
def extTreeNineAffinePart29 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    (.big [0, 2, 3, 4, 9] [3, 4, 1, 0] 2 1)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 3, 4, 5, 9] [4, 5, 3, 1, 0] 2 1)
            (.big [0, 2, 3, 4, 5, 9] [4, 5, 3, 1, 0] 2 1)
            (.big [0, 2, 3, 4, 5, 9] [4, 5, 3, 1, 0] 2 1)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 2, 3, 4, 5, 6, 9] [5, 1, 3, 0, 4, 6, 1] 6 2)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 2, 3, 4, 5, 6, 7, 9] [4, 6, 7, 5, 1, 3, 0, 2] 1 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [1, 5, 7, 3, 6, 8, 4, 6, 0, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [4, 2, 0, 6, 8, 5, 3, 1, 7, 2, 0] 7 2)
            (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [2, 6, 4, 3, 5, 0, 8, 1, 2, 7] 2 1)
            (.big [2, 8, 9] [0, 2, 1] 2 0))
          (.branch
            (.big [2, 8, 9] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [2, 6, 4, 0, 8, 7, 3, 2, 5, 1] 7 0)
            (.big [0, 2, 4, 5, 6, 7, 8, 9] [5, 7, 1, 4, 6, 2, 3, 0, 5, 7] 1 0)
            (.big [2, 7, 8, 9] [0, 1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [2, 7, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [2, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [2, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [0, 2, 3, 4, 5, 6, 9] [1, 4, 0, 6, 5, 1, 3, 2, 5] 6 3)
            (.big [2, 7, 8, 9] [2, 1, 3, 2] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 4, 5, 6, 7, 9] [1, 6, 2, 0, 3, 4, 1] 5 4)
            (.big [0, 2, 4, 5, 6, 7, 8, 9] [1, 4, 0, 7, 3, 2, 5, 1] 6 5)
            (.big [2, 6, 7, 8, 9] [1, 0, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [2, 6, 7, 9] [0, 1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [2, 6, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [2, 6, 9] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [2, 6, 7, 9] [2, 3, 1] 3 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [2, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
            (.big [0, 2, 3, 4, 5, 9] [3, 1, 0, 5, 2, 4, 1] 5 4)
            (.big [2, 6, 7, 8, 9] [0, 4, 2, 1, 3, 1] 3 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [2, 6, 7, 9] [2, 1, 3, 2] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 2, 4, 5, 6, 9] [2, 1, 5, 0, 3, 1] 4 3)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 4, 5, 8, 9] [5, 1, 3, 2, 4, 0, 5] 1 0)
            (.big [0, 2, 4, 5, 6, 7, 9] [3, 1, 2, 0, 6, 4, 1] 5 4)
            (.big [2, 5, 6, 7, 8, 9] [1, 2, 0, 3, 5, 4] 5 0)
            (.big [2, 8, 9] [0, 2, 1] 2 0))
          (.branch
            (.big [5, 8, 9] [2, 1] 2 0)
            (.big [2, 5, 6, 7, 9] [1, 2, 0, 4, 3] 4 0)
            (.big [5, 6, 7, 8, 9] [0, 1, 2, 4] 3 2)
            (.big [5, 6, 7, 8, 9] [0, 1, 2] 4 3)
            (.big [7, 8, 9] [0] 2 1))
          (.big [5, 6, 7, 9] [0, 1] 3 2))
        (.big [2, 5, 6, 9] [0, 1, 3, 2] 3 0)
        (.big [5, 6, 9] [0] 2 1))
      (.big [2, 5, 9] [0, 2, 1] 2 0))
    (.big [0, 2, 3, 4, 9] [3, 0, 4, 1, 3] 2 1)
    (.big [0, 2, 4, 9] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]` is correct. -/
theorem check_extTreeNineAffinePart29 :
    extTreeNineAffinePart29.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeNineAffinePart30 : ExtTree :=
  .branch
    extTreeNineAffinePart25
    extTreeNineAffinePart28
    extTreeNineAffinePart29
    (.big [0, 2, 3, 9] [1, 0, 2, 3] 2 0)
    (.big [2, 3, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart30 :
    extTreeNineAffinePart30.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeNineAffinePart25
    check_extTreeNineAffinePart28
    check_extTreeNineAffinePart29
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeNineAffinePart31 : ExtTree :=
  .branch
    (.big [0, 2, 9] [1, 2] 1 0)
    extTreeNineAffinePart8
    extTreeNineAffinePart24
    extTreeNineAffinePart30
    (.big [0, 2, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeNineAffinePart31 :
    extTreeNineAffinePart31.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart8
    check_extTreeNineAffinePart24
    check_extTreeNineAffinePart30
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, -1]`. -/
def extTreeNineAffinePart32 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    (.big [0, 1, 2, 3, 4, 9] [2, 3, 4, 5] 1 0)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 6, 9] [2, 5, 3, 1, 0, 1] 4 0)
            (.big [0, 1, 2, 3, 4, 5, 9] [3, 5, 6, 4, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 9] [6, 5, 3, 4, 2] 1 0)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 6, 9] [2, 3, 5, 4, 0, 1] 5 0)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 7, 9] [5, 4, 3, 2, 1, 0] 4 1)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 8, 9] [5, 3, 4, 2, 1, 0] 4 1)
            (.big [0, 1, 2, 3, 4, 9] [5, 4, 0, 2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 4, 9] [3, 5, 4, 2, 0, 1] 4 0)
            (.big [3, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [1, 8, 9] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 7, 9] [5, 2, 3, 1, 0, 1] 4 0)
            (.big [0, 1, 2, 3, 7, 9] [5, 4, 3, 2, 1, 0] 5 1)
            (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [3, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [1, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 4, 9] [5, 2, 4, 3, 0, 1] 4 0)
            (.big [3, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 6, 9] [5, 2, 3, 4, 1, 0] 3 1)
            (.big [0, 1, 2, 3, 6, 9] [2, 5, 4, 3, 1, 0] 5 1)
            (.big [3, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [3, 6, 7, 9] [1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [3, 6, 9] [2, 1] 2 0))
      (.branch
        (.big [1, 6, 9] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [1, 6, 7, 9] [2, 3, 1] 3 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [1, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
            (.big [0, 1, 2, 3, 6, 9] [5, 3, 4, 2, 1, 0] 4 1)
            (.big [3, 6, 7, 8, 9] [4, 2, 0, 3, 1] 3 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [3, 6, 7, 9] [1, 2, 3, 1] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 9] [6, 4, 2, 0, 5, 1] 3 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 5, 8, 9] [6, 2, 5, 3, 4, 1] 5 0)
            (.big [0, 1, 2, 3, 5, 9] [5, 4, 2, 3, 1, 0] 5 1)
            (.big [0, 1, 2, 3, 5, 8, 9] [6, 5, 1, 4, 3, 2] 6 0)
            (.big [3, 8, 9] [2, 1] 2 0))
          (.big [3, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
          (.big [5, 6, 7, 9] [0, 1] 3 2))
        (.big [3, 5, 6, 9] [1, 3, 2] 3 0)
        (.big [5, 6, 9] [0] 2 1))
      (.big [3, 5, 9] [2, 1] 2 0))
    (.big [0, 1, 2, 3, 4, 9] [0, 1, 3, 4, 5] 2 0)
    (.big [3, 4, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart32 :
    extTreeNineAffinePart32.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0]`. -/
def extTreeNineAffinePart33 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    (.big [0, 1, 2, 4, 9] [2, 3, 4, 0, 1] 2 0)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [3, 7, 6, 2, 5, 4] 1 0)
            (.big [0, 1, 2, 4, 5, 9] [4, 2, 3, 0, 1, 2, 5] 1 0)
            (.big [4, 5, 6, 7, 8, 9] [3, 5, 2, 1, 4] 1 0)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 4, 5, 6, 7, 9] [4, 2, 0, 5, 6, 1, 3, 0] 5 3)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 9] [6, 4, 7, 5, 2, 3, 0, 1] 2 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [8, 4, 6, 2, 5, 0, 7, 1, 3, 0] 3 2)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 8, 7, 4, 0, 5, 1, 2, 0, 3, 7, 9, 4, 0, 2, 0] 6 2)
            (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [3, 2, 8, 1, 7, 0, 5, 6, 8, 2, 6, 4] 8 0)
            (.big [1, 8, 9] [0, 2, 1] 2 0))
          (.branch
            (.big [1, 8, 9] [2, 1] 2 0)
            (.big [0, 1, 2, 4, 5, 6, 7, 9] [1, 0, 4, 7, 5, 3, 2, 1, 3, 6, 3] 2 1)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [4, 5, 2, 0, 3, 6, 1, 0, 7, 3] 7 5)
            (.big [1, 7, 8, 9] [0, 1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [1, 7, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [1, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [1, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [0, 1, 2, 4, 5, 6, 9] [4, 0, 1, 3, 0, 5, 6, 3, 2] 6 0)
            (.big [1, 7, 8, 9] [2, 1, 3, 2] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 6, 8, 9] [6, 3, 2, 4, 1, 0, 6, 0] 6 5)
            (.big [0, 1, 4, 5, 6, 7, 9] [4, 2, 3, 6, 0, 5, 1, 3, 4] 1 0)
            (.big [1, 6, 7, 8, 9] [1, 2, 3, 4, 3] 4 0)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [1, 6, 7, 9] [0, 1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [1, 6, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [1, 6, 9] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [1, 6, 7, 9] [2, 3, 1] 3 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [1, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
            (.big [0, 1, 2, 4, 5, 7, 9] [3, 1, 0, 5, 6, 4, 2, 1] 4 0)
            (.big [1, 6, 7, 8, 9] [4, 2, 0, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [1, 6, 7, 9] [2, 1, 3, 2] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 4, 5, 7, 9] [5, 2, 3, 1, 0, 4, 5] 3 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 8, 9] [5, 3, 1, 2, 4, 0, 5] 1 0)
            (.big [0, 1, 4, 5, 6, 9] [2, 3, 0, 4, 1, 5, 0] 5 3)
            (.big [4, 5, 6, 7, 8, 9] [1, 3, 5, 4, 2, 5] 2 0)
            (.big [1, 8, 9] [0, 2, 1] 2 0))
          (.branch
            (.big [5, 8, 9] [2, 1] 2 0)
            (.big [4, 5, 6, 7, 9] [2, 1, 4, 3, 4] 3 0)
            (.big [5, 6, 7, 8, 9] [0, 1, 2, 4] 3 2)
            (.big [5, 6, 7, 8, 9] [0, 1, 2] 4 3)
            (.big [7, 8, 9] [0] 2 1))
          (.big [5, 6, 7, 9] [0, 1] 3 2))
        (.big [1, 5, 6, 9] [0, 1, 3, 2] 3 0)
        (.big [5, 6, 9] [0] 2 1))
      (.big [1, 5, 9] [0, 2, 1] 2 0))
    (.big [0, 1, 2, 4, 9] [0, 1, 2, 3, 0, 4] 2 0)
    (.big [0, 1, 4, 9] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart33 :
    extTreeNineAffinePart33.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 1]`. -/
def extTreeNineAffinePart34 : ExtTree :=
  .branch
    (.big [0, 4, 9] [1, 2] 1 0)
    (.big [0, 1, 2, 3, 4, 9] [1, 0, 2, 4, 5] 3 1)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 4, 5, 6, 7, 8, 9] [7, 5, 3, 2, 6, 4] 1 0)
            (.big [0, 1, 2, 4, 5, 9] [4, 2, 5, 3, 0, 1] 2 0)
            (.big [4, 5, 6, 7, 8, 9] [2, 3, 5, 1, 4] 1 0)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 9] [6, 4, 7, 5, 2, 1, 0] 3 1)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [7, 4, 2, 0, 3, 8, 6, 1] 5 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 9] [1, 0, 5, 4, 2, 1, 3] 4 1)
            (.big [0, 1, 2, 3, 4, 9] [1, 0, 5, 4, 2, 1, 3] 4 1)
            (.big [0, 1, 2, 3, 8, 9] [2, 1, 5, 0, 4, 1, 3] 4 1)
            (.big [1, 8, 9] [0, 2, 1] 2 0))
          (.branch
            (.big [3, 8, 9] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 9] [5, 3, 1, 2, 5, 0, 5] 4 0)
            (.big [0, 1, 2, 3, 7, 9] [1, 5, 4, 2, 0, 3, 1] 5 3)
            (.big [1, 7, 8, 9] [0, 1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [1, 7, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [3, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [3, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 4, 7, 9] [2, 0, 3, 6, 4, 0, 1, 6] 5 1)
            (.big [3, 7, 8, 9] [2, 1, 3, 2] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [1, 3, 5, 6, 8, 9] [5, 1, 3, 2, 0, 5, 4] 5 2)
            (.big [0, 1, 2, 3, 6, 9] [2, 4, 0, 3, 1, 5, 0] 5 4)
            (.big [5, 6, 7, 8, 9] [1, 0, 2, 4, 3] 4 1)
            (.big [6, 7, 8, 9] [0, 1] 3 2))
          (.big [1, 6, 7, 9] [0, 1, 3, 2] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [1, 6, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 6, 9] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [3, 6, 7, 9] [2, 3, 1] 3 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [3, 6, 7, 8, 9] [2, 3, 4, 1] 4 0)
            (.big [0, 1, 2, 3, 5, 9] [2, 3, 5, 4, 0, 1, 3] 5 1)
            (.big [3, 6, 7, 8, 9] [4, 2, 0, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [3, 6, 7, 9] [2, 1, 3, 2] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 9] [4, 6, 5, 3, 1, 2] 6 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 9] [6, 5, 2, 1, 3, 4] 6 0)
            (.big [0, 1, 4, 5, 6, 9] [1, 2, 5, 0, 3, 1] 4 3)
            (.big [4, 5, 6, 7, 8, 9] [1, 5, 2, 3, 0, 5, 4] 1 0)
            (.big [1, 8, 9] [0, 2, 1] 2 0))
          (.branch
            (.big [5, 8, 9] [2, 1] 2 0)
            (.big [4, 5, 6, 7, 9] [2, 1, 4, 0, 3] 4 1)
            (.big [5, 6, 7, 8, 9] [0, 1, 2, 4] 3 2)
            (.big [5, 6, 7, 8, 9] [0, 1, 2] 4 3)
            (.big [7, 8, 9] [0] 2 1))
          (.big [5, 6, 7, 9] [0, 1] 3 2))
        (.big [1, 5, 6, 9] [0, 1, 3, 2] 3 0)
        (.big [5, 6, 9] [0] 2 1))
      (.big [1, 5, 9] [0, 2, 1] 2 0))
    (.big [0, 1, 2, 3, 4, 9] [2, 0, 1, 3, 4] 5 0)
    (.big [0, 1, 4, 9] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart34 :
    extTreeNineAffinePart34.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]`. -/
def extTreeNineAffinePart35 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1, 2] 1 0)
    extTreeNineAffinePart32
    extTreeNineAffinePart33
    extTreeNineAffinePart34
    (.big [1, 3, 9] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]` is correct. -/
theorem check_extTreeNineAffinePart35 :
    extTreeNineAffinePart35.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart32
    check_extTreeNineAffinePart33
    check_extTreeNineAffinePart34
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, 1]`. -/
def extTreeNineAffinePart36 : ExtTree :=
  .branch
    (.big [1, 3, 9] [2, 1] 2 0)
    (.branch
      (.big [0, 4, 9] [1, 2] 1 0)
      (.big [0, 1, 2, 4, 9] [0, 1, 2, 4] 3 0)
      (.branch
        (.big [4, 5, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 4, 5, 9] [0, 1, 2, 4, 5] 3 0)
        (.branch
          (.big [5, 6, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 6, 9] [0, 1, 2, 4, 0] 4 3)
          (.branch
            (.big [6, 7, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 7, 9] [0, 1, 2, 4, 0] 4 3)
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 1, 2, 8, 9] [0, 1, 2, 4, 0] 4 3)
              (.big [0, 1, 2, 4, 5, 6, 9] [2, 5, 3, 0, 6, 1, 4, 2] 1 0)
              (.big [0, 1, 2, 4, 7, 9] [1, 0, 5, 4, 3, 2, 1] 2 0)
              (.big [3, 8, 9] [2, 1] 2 0))
            (.branch
              (.big [2, 8, 9] [2, 1] 2 0)
              (.big [0, 1, 2, 8, 9] [0, 1, 2, 4, 0] 4 3)
              (.big [0, 1, 2, 7, 9] [1, 4, 0, 3, 1, 2] 3 1)
              (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
              (.big [7, 8, 9] [0] 2 1))
            (.big [3, 7, 9] [2, 1] 2 0))
          (.branch
            (.big [2, 7, 9] [2, 1] 2 0)
            (.big [0, 1, 2, 7, 9] [0, 1, 2, 4, 0] 4 3)
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 1, 2, 8, 9] [0, 1, 2, 4, 0] 4 3)
              (.big [0, 1, 2, 4, 5, 6, 7, 9] [5, 7, 6, 3, 1, 4, 2] 7 0)
              (.big [3, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
              (.big [6, 7, 8, 9] [0, 1] 3 2))
            (.big [3, 6, 7, 9] [1, 3, 2] 3 0)
            (.big [6, 7, 9] [0] 2 1))
          (.big [3, 6, 9] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 6, 9] [0, 1, 2, 4, 0] 4 3)
          (.branch
            (.big [6, 7, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 7, 9] [0, 1, 2, 4, 0] 4 3)
            (.branch
              (.big [7, 8, 9] [1, 2] 1 0)
              (.big [0, 1, 2, 8, 9] [0, 1, 2, 4, 0] 4 3)
              (.big [0, 1, 2, 4, 5, 9] [5, 4, 1, 2, 3] 5 0)
              (.big [3, 5, 6, 7, 8, 9] [3, 1, 2, 5, 4] 5 0)
              (.big [3, 8, 9] [2, 1] 2 0))
            (.big [3, 5, 6, 7, 9] [1, 2, 4, 3] 4 0)
            (.big [5, 6, 7, 9] [0, 1] 3 2))
          (.big [3, 5, 6, 9] [1, 3, 2] 3 0)
          (.big [5, 6, 9] [0] 2 1))
        (.big [3, 5, 9] [2, 1] 2 0))
      (.big [0, 1, 2, 4, 9] [0, 1, 2, 3] 4 0)
      (.big [3, 4, 9] [2, 1] 2 0))
    (.big [0, 1, 2, 3, 9] [1, 0, 4, 2, 1] 3 2)
    (.big [0, 1, 2, 3, 9] [1, 0, 2, 4] 3 1)
    (.big [2, 3, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 1, 1]` is correct. -/
theorem check_extTreeNineAffinePart36 :
    extTreeNineAffinePart36.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1]`. -/
def extTreeNineAffinePart37 : ExtTree :=
  .branch
    (.big [0, 2, 9] [1, 2] 1 0)
    (.branch
      (.big [2, 3, 9] [1] 2 0)
      (.big [0, 1, 2, 3, 9] [2, 3, 4] 1 0)
      (.big [0, 1, 2, 3, 9] [2, 3, 4, 0, 1] 3 0)
      (.big [0, 2, 3, 9] [3, 1, 2] 1 0)
      (.big [2, 3, 9] [2] 1 0))
    extTreeNineAffinePart35
    extTreeNineAffinePart36
    (.big [0, 1, 2, 9] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1]` is correct. -/
theorem check_extTreeNineAffinePart37 :
    extTreeNineAffinePart37.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineAffinePart35
    check_extTreeNineAffinePart36
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeNineAffinePart38 : ExtTree :=
  .branch
    (.big [0, 1, 9] [1, 2] 1 0)
    extTreeNineAffinePart7
    extTreeNineAffinePart31
    extTreeNineAffinePart37
    (.big [0, 1, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeNineAffinePart38 :
    extTreeNineAffinePart38.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart7
    check_extTreeNineAffinePart31
    check_extTreeNineAffinePart37
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -2]`. -/
def extTreeNineAffinePart39 : ExtTree :=
  .branch
    (.big [0, 1, 2, 9] [1, 2] 3 0)
    (.big [0, 1, 2, 9] [1, 2, 3] 1 0)
    (.branch
      (.big [1, 3, 9] [0, 2] 1 0)
      (.big [1, 3, 9] [0, 2, 0] 2 1)
      (.branch
        (.big [0, 1, 4, 9] [1, 2] 3 0)
        (.big [0, 1, 4, 9] [1, 2, 3] 1 0)
        (.branch
          (.big [1, 5, 9] [0, 2] 1 0)
          (.big [1, 5, 9] [0, 2, 0] 2 1)
          (.branch
            (.big [1, 6, 9] [0, 2] 1 0)
            (.big [1, 6, 9] [0, 2, 0] 2 1)
            (.branch
              (.big [1, 7, 9] [0, 2] 1 0)
              (.big [1, 7, 9] [0, 2, 0] 2 1)
              (.branch
                (.big [1, 8, 9] [0, 2] 1 0)
                (.big [1, 8, 9] [0, 2, 0] 2 1)
                (.big [0, 1, 2, 4, 5, 9] [2, 0, 5, 3, 1, 2, 4] 3 2)
                (.big [1, 8, 9] [2, 0] 2 1)
                (.big [1, 8, 9] [2] 1 0))
              (.big [1, 7, 9] [2, 0] 2 1)
              (.big [1, 7, 9] [2] 1 0))
            (.big [1, 6, 9] [2, 0] 2 1)
            (.big [1, 6, 9] [2] 1 0))
          (.big [1, 5, 9] [2, 0] 2 1)
          (.big [1, 5, 9] [2] 1 0))
        (.big [0, 1, 4, 9] [3, 0] 2 1)
        (.big [0, 4, 9] [0] 2 1))
      (.big [1, 3, 9] [2, 0] 2 1)
      (.big [1, 3, 9] [2] 1 0))
    (.big [0, 1, 2, 9] [3, 0] 2 1)
    (.big [0, 2, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -2]` is correct. -/
theorem check_extTreeNineAffinePart39 :
    extTreeNineAffinePart39.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -2] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0, -1]`. -/
def extTreeNineAffinePart40 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [0, 1, 2, 4, 5, 9] [1, 2, 3, 4] 5 0)
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [4, 5, 6, 7, 9] [1, 2, 3] 4 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4, 0] 4 2)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [2, 4, 5, 6, 7, 9] [3, 4, 2, 0, 5, 1] 5 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 5, 9] [3, 1, 2, 5, 4, 0] 5 3)
          (.big [0, 1, 2, 4, 5, 9] [4, 3, 2, 1, 0, 5, 0] 5 4)
          (.big [0, 1, 2, 4, 5, 7, 8, 9] [4, 5, 2, 3, 1, 7, 0] 7 6)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 4, 5, 6, 7, 9] [5, 1, 7, 4, 3, 2] 6 0)
          (.big [0, 1, 2, 4, 7, 9] [1, 2, 3, 5, 0] 5 4)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 2, 4, 5, 6, 9] [3, 1, 5, 2, 4] 2 0)
          (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [4, 5, 6, 7, 9] [1, 4, 2, 0] 3 2)
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.big [0, 1, 2, 4, 5, 9] [1, 2, 3, 5] 4 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart40 :
    extTreeNineAffinePart40.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0, 0]`. -/
def extTreeNineAffinePart41 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [4, 5, 6, 7, 8, 9] [2, 1, 4, 5, 3, 1] 3 0)
          (.big [0, 1, 2, 4, 5, 6, 9] [4, 3, 5, 3, 2, 1, 6, 0] 6 4)
          (.big [4, 5, 6, 7, 8, 9] [5, 2, 3, 1, 4] 1 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 9] [3, 6, 4, 5, 2, 1, 0, 7, 0] 7 3)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [7, 4, 1, 2, 0, 8, 6, 5, 3, 0] 5 1)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 6, 4, 2, 1, 0, 3, 9, 7, 0, 5] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 7, 2, 7, 1, 7, 0, 4, 0, 6, 5, 0, 3, 0, 7, 1, 2, 5, 0, 3, 9, 6, 8, 3, 1, 6, 3] 4 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 7, 4, 1, 6, 4, 9, 2, 8, 0, 6, 3] 8 2)
          (.big [2, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 6, 5, 1, 9, 2, 8, 7, 0, 7] 3 0)
          (.big [0, 4, 5, 6, 7, 8, 9] [4, 2, 1, 0, 6, 3, 4] 5 3)
          (.big [2, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [2, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 9] [5, 3, 1, 2, 7, 4, 0, 3, 6] 7 0)
          (.big [2, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [2, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [2, 6, 7, 9] [1, 3, 2] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [2, 6, 9] [2, 1] 2 0))
    (.branch
      (.big [0, 6, 9] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [0, 6, 7, 9] [2, 3, 1] 3 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [0, 4, 5, 8, 9] [0, 1, 4, 2] 4 3)
          (.big [0, 1, 2, 3, 4, 5, 7, 9] [6, 1, 2, 3, 7, 4, 0, 5] 3 0)
          (.big [0, 4, 5, 8, 9] [0, 1, 2, 4, 2] 4 3)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [2, 6, 7, 9] [1, 2, 3, 1] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.big [0, 4, 5, 6, 9] [0, 1, 2, 4] 3 2)
      (.big [0, 4, 5, 6, 9] [0, 1, 2] 4 3)
      (.big [5, 6, 9] [0] 2 1))
    (.big [0, 4, 5, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart41 :
    extTreeNineAffinePart41.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0, 1]`. -/
def extTreeNineAffinePart42 : ExtTree :=
  .branch
    (.big [0, 4, 5, 9] [0, 3] 2 1)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [0, 4, 5, 6, 9] [0, 3, 4] 2 1)
      (.branch
        (.big [0, 4, 7, 9] [0, 3] 2 1)
        (.big [0, 4, 7, 9] [0, 3, 1] 3 2)
        (.branch
          (.big [0, 4, 8, 9] [0, 3] 2 1)
          (.big [0, 4, 8, 9] [0, 3, 1] 3 2)
          (.big [0, 1, 2, 3, 4, 7, 9] [1, 6, 5, 4, 2, 0, 4, 3] 4 2)
          (.big [0, 4, 8, 9] [0, 1, 3, 1] 3 2)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [0, 4, 7, 9] [0, 1, 3, 1] 3 2)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [0, 4, 6, 9] [0, 1, 3, 1] 3 2)
      (.big [5, 6, 9] [2] 1 0))
    (.big [0, 4, 5, 9] [0, 1, 3] 2 1)
    (.big [0, 4, 5, 9] [0, 1] 3 2)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart42 :
    extTreeNineAffinePart42.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0]`. -/
def extTreeNineAffinePart43 : ExtTree :=
  .branch
    (.big [0, 1, 2, 4, 9] [1, 2, 3] 4 0)
    extTreeNineAffinePart40
    extTreeNineAffinePart41
    extTreeNineAffinePart42
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1, 0]` is correct. -/
theorem check_extTreeNineAffinePart43 :
    extTreeNineAffinePart43.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart40
    check_extTreeNineAffinePart41
    check_extTreeNineAffinePart42
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1]`. -/
def extTreeNineAffinePart44 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1] 2 0)
    (.big [0, 1, 2, 3, 9] [1, 3, 2, 4] 2 0)
    extTreeNineAffinePart43
    (.big [0, 1, 2, 3, 9] [1, 4, 2, 3] 2 0)
    (.big [2, 3, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1]` is correct. -/
theorem check_extTreeNineAffinePart44 :
    extTreeNineAffinePart44.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineAffinePart43
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, -1]`. -/
def extTreeNineAffinePart45 : ExtTree :=
  .branch
    (.big [0, 1, 4, 9] [1, 2, 3] 2 0)
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [0, 1, 4, 5, 9] [1, 3, 2, 4] 2 0)
      (.branch
        (.big [4, 5, 6, 9] [1, 2] 3 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [4, 5, 6, 7, 9] [1, 2, 3] 4 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
            (.big [4, 5, 6, 7, 9] [2, 1, 4, 3, 0] 4 1)
            (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [3, 4, 5, 6, 7, 9] [4, 2, 0, 3, 5, 1] 5 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [3, 4, 5, 6, 7, 8, 9] [2, 4, 0, 3, 5, 6, 1] 6 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 9] [6, 3, 5, 2, 4, 1, 5, 0, 7] 4 0)
            (.big [3, 4, 5, 6, 7, 8, 9] [6, 4, 2, 3, 1, 5, 1] 5 0)
            (.big [4, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [0, 8, 9] [2, 1] 2 0)
            (.big [3, 4, 5, 6, 7, 9] [5, 3, 2, 0, 4, 1] 4 0)
            (.big [4, 5, 6, 7, 8, 9] [5, 3, 1, 2, 0, 4] 3 0)
            (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [4, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [3, 4, 5, 6, 9] [4, 2, 1, 3, 1] 3 0)
            (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.big [4, 5, 6, 7, 9] [1, 4, 2, 0] 3 2)
          (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [4, 5, 6, 9] [1, 3] 2 0))
      (.big [0, 1, 4, 5, 9] [1, 4, 2, 3] 2 0)
      (.big [4, 5, 9] [2] 1 0))
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 5, 6, 7, 8, 9] [6, 3, 4, 5, 0, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 9] [2, 5, 3, 4, 6, 7, 3, 1, 4, 0] 5 4)
            (.big [4, 5, 6, 7, 8, 9] [5, 3, 2, 1, 4] 1 0)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [1, 3, 4, 5, 6, 7, 9] [4, 5, 6, 3, 1, 0, 6, 4, 6] 4 2)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 6, 7, 8, 9] [4, 6, 3, 2, 0, 5, 1, 4, 6] 4 1)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.next .ellipticE₈ [1, 3, 2, 8, 7, 6, 5, 4] [0, 9, 1, 2, 3, 4, 5, 6, 7, 8])
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 2, 4, 7, 0, 5, 1, 4, 7, 2, 9, 0, 8, 3, 6, 0, 3, 5, 8, 3, 4, 1, 6, 8] 5 1)
            (.big [0, 3, 4, 5, 6, 7, 8, 9] [7, 5, 3, 4, 2, 0, 6, 1] 7 6)
            (.big [3, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [0, 8, 9] [2, 1] 2 0)
            (.big [0, 3, 4, 5, 6, 7, 9] [6, 3, 2, 4, 0, 5, 1] 6 5)
            (.big [0, 4, 5, 6, 7, 8, 9] [3, 1, 0, 4, 6, 2, 4] 5 2)
            (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [3, 7, 9] [2, 1] 2 0))
        (.big [0, 3, 4, 5, 6, 9] [0, 2, 3, 5, 4] 5 1)
        (.big [3, 6, 9] [2, 1] 2 0))
      (.big [0, 3, 4, 5, 9] [0, 2, 4, 3] 4 1)
      (.big [0, 4, 5, 9] [0, 1] 3 2))
    (.big [0, 3, 4, 9] [0, 3, 2] 3 1)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart45 :
    extTreeNineAffinePart45.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0, -1]`. -/
def extTreeNineAffinePart46 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [0, 1, 4, 5, 9] [1, 3, 2, 4] 2 0)
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [4, 5, 6, 7, 9] [1, 2, 3] 4 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
          (.big [0, 1, 4, 5, 6, 9] [4, 1, 3, 2, 5] 2 0)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [2, 4, 5, 6, 7, 8, 9] [4, 0, 2, 5, 3, 6, 1] 6 4)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 6, 7, 8, 9] [2, 4, 6, 7, 5, 1, 3, 8] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 6, 5, 6, 1, 4, 0, 9, 7, 5, 0, 6, 3, 8, 2, 0, 5, 7] 1 0)
          (.big [0, 1, 2, 4, 5, 6, 7, 8, 9] [2, 5, 3, 8, 6, 4, 0, 7, 1, 0] 2 1)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [1, 2, 4, 5, 6, 7, 9] [1, 3, 6, 4, 0, 2, 5] 6 2)
          (.big [4, 5, 6, 7, 8, 9] [2, 1, 3, 5, 0, 4] 3 0)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 4, 5, 6, 9] [1, 5, 3, 2, 4] 2 0)
          (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [4, 5, 6, 7, 9] [1, 4, 2, 0] 3 2)
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.big [0, 1, 4, 5, 9] [1, 4, 2, 3] 2 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart46 :
    extTreeNineAffinePart46.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0, 0]`. -/
def extTreeNineAffinePart47 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [4, 5, 6, 7, 8, 9] [3, 1, 4, 5, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 7, 2, 6, 4, 8, 0, 7, 9, 1, 3, 9, 8, 0, 6, 5, 1, 2, 1, 5] 8 1)
          (.big [4, 5, 6, 7, 8, 9] [5, 1, 3, 4, 2, 1] 2 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.next .ellipticE₈ [2, 0, 3, 4, 9, 0, 1, 5] [2, 9, 4, 5, 3, 1, 0, 6, 7, 8])
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [6, 0, 4, 8, 4, 7, 3, 1, 5, 8, 5, 6, 5, 2] 8 6)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 8, 9] [4, 0, 5, 2, 8, 4, 7, 3, 1, 0, 2, 7] 6 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [0, 5, 7, 2, 4, 0, 8, 6, 1, 3, 5, 0, 2] 6 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [0, 6, 4, 2, 1, 3, 5, 8, 7] 8 1)
          (.big [1, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 4, 5, 6, 7, 9] [0, 3, 2, 4, 1, 6, 5] 6 1)
          (.big [0, 4, 5, 6, 7, 8, 9] [4, 1, 0, 2, 6, 3, 4] 5 3)
          (.big [1, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [1, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 2, 4, 5, 6, 9] [2, 0, 1, 3, 5, 4] 5 1)
          (.big [1, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [1, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [1, 6, 7, 9] [1, 3, 2] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [1, 6, 9] [2, 1] 2 0))
    (.big [0, 2, 4, 5, 9] [0, 1, 2, 4, 3] 4 1)
    (.big [0, 4, 5, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart47 :
    extTreeNineAffinePart47.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0]`. -/
def extTreeNineAffinePart48 : ExtTree :=
  .branch
    (.big [0, 1, 4, 9] [1, 2, 3] 2 0)
    extTreeNineAffinePart46
    extTreeNineAffinePart47
    (.big [0, 2, 4, 9] [0, 1, 2, 3] 2 0)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart48 :
    extTreeNineAffinePart48.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart46
    check_extTreeNineAffinePart47
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 1]`. -/
def extTreeNineAffinePart49 : ExtTree :=
  .branch
    (.big [3, 4, 9] [2, 1] 2 0)
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [3, 4, 5, 9] [2, 3, 1] 3 0)
      (.branch
        (.big [4, 5, 6, 9] [1, 2] 3 0)
        (.big [0, 2, 3, 6, 9] [0, 1, 4, 2] 4 3)
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 7, 9] [0, 1, 4, 2] 4 3)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 3, 8, 9] [0, 1, 4, 2] 4 3)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [5, 1, 8, 7, 4, 2, 3, 6, 0] 4 3)
            (.big [0, 2, 3, 8, 9] [0, 1, 2, 4, 2] 4 3)
            (.big [4, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 9] [2, 1] 2 0)
            (.big [0, 2, 3, 8, 9] [0, 1, 4, 2] 4 3)
            (.big [0, 2, 3, 7, 9] [0, 1, 2, 4, 2] 4 3)
            (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [4, 7, 9] [2, 1] 2 0))
        (.big [0, 2, 3, 6, 9] [0, 1, 2, 4, 2] 4 3)
        (.big [4, 5, 6, 9] [1, 3] 2 0))
      (.big [0, 1, 4, 5, 9] [1, 4, 2, 3] 2 0)
      (.big [4, 5, 9] [2] 1 0))
    (.big [0, 2, 3, 4, 9] [0, 1, 2, 4, 2] 4 3)
    (.big [0, 2, 3, 4, 9] [0, 1, 2, 4] 3 2)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 1]` is correct. -/
theorem check_extTreeNineAffinePart49 :
    extTreeNineAffinePart49.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]`. -/
def extTreeNineAffinePart50 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1, 2] 1 0)
    extTreeNineAffinePart45
    extTreeNineAffinePart48
    extTreeNineAffinePart49
    (.big [0, 2, 3, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]` is correct. -/
theorem check_extTreeNineAffinePart50 :
    extTreeNineAffinePart50.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart45
    check_extTreeNineAffinePart48
    check_extTreeNineAffinePart49
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]`. -/
def extTreeNineAffinePart51 : ExtTree :=
  .branch
    (.big [0, 2, 3, 9] [0, 3] 2 1)
    (.branch
      (.big [0, 2, 4, 9] [3, 0] 2 1)
      (.branch
        (.big [4, 5, 9] [1] 2 0)
        (.big [0, 2, 5, 9] [0, 3, 1] 3 2)
        (.branch
          (.big [0, 2, 6, 9] [0, 3] 2 1)
          (.big [0, 2, 6, 9] [0, 3, 1] 3 2)
          (.branch
            (.big [0, 2, 7, 9] [0, 3] 2 1)
            (.big [0, 2, 7, 9] [0, 3, 1] 3 2)
            (.branch
              (.big [0, 2, 8, 9] [0, 3] 2 1)
              (.big [0, 2, 8, 9] [0, 3, 1] 3 2)
              (.big [0, 1, 2, 4, 5, 6, 9] [5, 1, 3, 6, 4, 0, 2] 4 0)
              (.big [0, 2, 8, 9] [0, 1, 3, 1] 3 2)
              (.big [4, 8, 9] [2, 1] 2 0))
            (.big [0, 2, 7, 9] [0, 1, 3, 1] 3 2)
            (.big [4, 7, 9] [2, 1] 2 0))
          (.big [0, 2, 6, 9] [0, 1, 3, 1] 3 2)
          (.big [4, 5, 6, 9] [1, 3] 2 0))
        (.big [0, 2, 5, 9] [0, 1, 3, 1] 3 2)
        (.big [4, 5, 9] [2] 1 0))
      (.big [0, 2, 4, 9] [0, 1, 2, 3] 1 0)
      (.big [0, 2, 4, 9] [0, 1, 2] 3 0)
      (.big [0, 4, 9] [0] 2 1))
    (.big [0, 2, 3, 9] [0, 1, 3] 2 1)
    (.big [0, 2, 3, 9] [0, 1] 3 2)
    (.big [2, 3, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]` is correct. -/
theorem check_extTreeNineAffinePart51 :
    extTreeNineAffinePart51.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1]`. -/
def extTreeNineAffinePart52 : ExtTree :=
  .branch
    (.big [0, 1, 2, 9] [1, 2, 3] 2 0)
    extTreeNineAffinePart44
    extTreeNineAffinePart50
    extTreeNineAffinePart51
    (.big [0, 2, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1]` is correct. -/
theorem check_extTreeNineAffinePart52 :
    extTreeNineAffinePart52.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart44
    check_extTreeNineAffinePart50
    check_extTreeNineAffinePart51
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, -1]`. -/
def extTreeNineAffinePart53 : ExtTree :=
  .branch
    (.big [0, 2, 3, 4, 9] [1, 2, 3] 4 0)
    (.big [0, 2, 3, 4, 9] [2, 1, 3, 4] 1 0)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.big [2, 3, 5, 9] [1, 0, 3, 0] 3 2)
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.big [2, 3, 6, 9] [1, 0, 3, 0] 3 2)
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.big [2, 3, 7, 9] [1, 0, 3, 0] 3 2)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [2, 3, 8, 9] [1, 0, 3, 0] 3 2)
            (.big [0, 1, 2, 3, 4, 5, 7, 9] [3, 4, 0, 6, 2, 7, 5, 1, 4] 7 1)
            (.big [2, 3, 8, 9] [1, 3, 0] 3 2)
            (.big [2, 3, 8, 9] [1, 3] 2 0))
          (.big [2, 3, 7, 9] [1, 3, 0] 3 2)
          (.big [2, 3, 7, 9] [1, 3] 2 0))
        (.big [2, 3, 6, 9] [1, 3, 0] 3 2)
        (.big [2, 3, 6, 9] [1, 3] 2 0))
      (.big [2, 3, 5, 9] [1, 3, 0] 3 2)
      (.big [0, 4, 5, 9] [0, 1] 3 2))
    (.big [0, 3, 4, 9] [0, 3, 2] 3 1)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, -1]` is correct. -/
theorem check_extTreeNineAffinePart53 :
    extTreeNineAffinePart53.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, -1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0, -1]`. -/
def extTreeNineAffinePart54 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [0, 2, 4, 5, 9] [1, 3, 2, 4] 2 0)
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [4, 5, 6, 7, 9] [1, 2, 3] 4 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4, 0] 4 2)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [4, 5, 6, 7, 8, 9] [3, 1, 4, 2, 5, 0] 5 3)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 6, 1, 4, 2, 7] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [6, 1, 4, 2, 6, 7, 0, 3, 5, 8, 1, 0, 1, 0] 6 1)
          (.big [0, 2, 4, 5, 6, 7, 8, 9] [3, 5, 4, 1, 7, 2, 6] 2 0)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 4, 5, 6, 7, 9] [4, 3, 1, 6, 2, 5] 2 0)
          (.big [4, 5, 6, 7, 8, 9] [5, 3, 1, 0, 2, 3] 4 2)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [2, 4, 5, 6, 9] [2, 4, 1, 0, 3] 4 1)
          (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [4, 5, 6, 7, 9] [1, 4, 2, 0] 3 2)
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.big [0, 2, 4, 5, 9] [1, 4, 2, 3] 2 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart54 :
    extTreeNineAffinePart54.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0, 0]`. -/
def extTreeNineAffinePart55 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [4, 5, 6, 7, 8, 9] [1, 4, 5, 3, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [5, 2, 6, 4, 1, 0, 8, 7, 3, 1, 6, 0] 8 1)
          (.big [4, 5, 6, 7, 8, 9] [5, 3, 2, 1, 4] 1 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 7, 5, 1, 9, 6, 2, 8, 0, 4, 6, 5, 3, 6] 9 5)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.next .ellipticE₈ [1, 9, 7, 0, 8, 6, 4, 7] [1, 6, 0, 7, 5, 4, 8, 9, 2, 3])
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 8, 9] [4, 0, 5, 1, 2, 8, 0, 7, 3, 6, 4, 5, 7, 8, 2, 4, 2, 6, 1] 8 7)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 4, 0, 6, 2, 1, 5, 3, 0, 9, 2, 6, 4, 8, 0, 2, 9] 6 0)
          (.big [0, 1, 4, 5, 6, 7, 8, 9] [0, 5, 3, 2, 1, 0, 4, 7, 6] 7 0)
          (.big [2, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 4, 5, 6, 7, 9] [3, 0, 4, 1, 2, 6, 5] 6 1)
          (.big [0, 4, 5, 6, 7, 8, 9] [1, 2, 4, 0, 3, 6, 5] 6 4)
          (.big [2, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [2, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 4, 5, 6, 9] [3, 0, 1, 2, 5, 4] 5 1)
          (.big [2, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [2, 6, 7, 8, 9] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [2, 6, 7, 9] [1, 3, 2] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [2, 6, 9] [2, 1] 2 0))
    (.big [0, 1, 4, 5, 9] [0, 1, 2, 4, 3] 4 1)
    (.big [0, 4, 5, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart55 :
    extTreeNineAffinePart55.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0]`. -/
def extTreeNineAffinePart56 : ExtTree :=
  .branch
    (.big [0, 2, 4, 9] [1, 2, 3] 2 0)
    extTreeNineAffinePart54
    extTreeNineAffinePart55
    (.big [0, 1, 4, 9] [0, 1, 2, 3] 2 0)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0]` is correct. -/
theorem check_extTreeNineAffinePart56 :
    extTreeNineAffinePart56.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart54
    check_extTreeNineAffinePart55
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 1]`. -/
def extTreeNineAffinePart57 : ExtTree :=
  .branch
    (.big [3, 4, 9] [2, 1] 2 0)
    (.big [2, 3, 4, 9] [0, 1, 3, 0] 3 2)
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.big [2, 3, 5, 9] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.big [2, 3, 6, 9] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.big [2, 3, 7, 9] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [2, 3, 8, 9] [0, 1, 3, 0] 3 2)
            (.big [0, 1, 2, 3, 4, 5, 9] [4, 2, 0, 4, 2, 1, 5, 3, 6, 4] 6 5)
            (.big [2, 3, 8, 9] [1, 0, 3, 1] 3 2)
            (.big [2, 8, 9] [2, 1] 2 0))
          (.big [2, 3, 7, 9] [1, 0, 3, 1] 3 2)
          (.big [2, 7, 9] [2, 1] 2 0))
        (.big [2, 3, 6, 9] [1, 0, 3, 1] 3 2)
        (.big [2, 6, 9] [2, 1] 2 0))
      (.big [2, 3, 5, 9] [1, 0, 3, 1] 3 2)
      (.big [0, 4, 5, 9] [0, 1] 3 2))
    (.big [0, 1, 4, 9] [0, 1, 2, 3] 2 0)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 1]` is correct. -/
theorem check_extTreeNineAffinePart57 :
    extTreeNineAffinePart57.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]`. -/
def extTreeNineAffinePart58 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1] 2 0)
    extTreeNineAffinePart53
    extTreeNineAffinePart56
    extTreeNineAffinePart57
    (.big [2, 3, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart58 :
    extTreeNineAffinePart58.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart53
    check_extTreeNineAffinePart56
    check_extTreeNineAffinePart57
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, -1]`. -/
def extTreeNineAffinePart59 : ExtTree :=
  .branch
    (.big [3, 4, 9] [0, 2, 1] 2 0)
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [3, 4, 5, 9] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [4, 5, 6, 9] [1, 2] 3 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [4, 5, 6, 7, 9] [1, 2, 3] 4 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
            (.big [3, 4, 5, 6, 9] [3, 2, 1, 4, 1] 4 0)
            (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [3, 4, 5, 6, 7, 9] [3, 0, 2, 4, 5, 1] 5 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [3, 4, 5, 6, 7, 8, 9] [0, 3, 2, 5, 6, 4, 1, 0] 6 1)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 3, 4, 7, 0, 5, 3, 0, 1, 3, 6, 9, 0, 4, 2, 5, 3, 2, 9, 8, 7, 3] 8 6)
            (.big [3, 4, 5, 6, 7, 8, 9] [6, 4, 2, 3, 1, 5, 1] 5 0)
            (.big [4, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [0, 8, 9] [2, 1] 2 0)
            (.big [3, 4, 5, 6, 7, 9] [5, 3, 2, 1, 4, 1] 4 0)
            (.big [4, 5, 6, 7, 8, 9] [5, 3, 1, 2, 3, 0] 4 2)
            (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [4, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 7, 9] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
            (.big [3, 4, 5, 6, 9] [4, 2, 0, 1, 3] 4 1)
            (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.big [4, 5, 6, 7, 9] [1, 4, 2, 0] 3 2)
          (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [4, 5, 6, 9] [1, 3] 2 0))
      (.big [3, 4, 5, 9] [1, 2, 3, 1] 3 0)
      (.big [4, 5, 9] [2] 1 0))
    (.branch
      (.big [4, 5, 9] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 9] [1] 2 0)
        (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 5, 6, 7, 8, 9] [0, 4, 5, 3, 6, 2] 6 1)
            (.next .ellipticE₈ [1, 0, 9, 2, 4] [1, 9, 0, 4, 3, 2, 5, 6, 7, 8])
            (.big [4, 5, 6, 7, 8, 9] [3, 5, 2, 1, 4] 1 0)
            (.big [5, 8, 9] [2, 1] 2 0))
          (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
        (.big [5, 6, 9] [2] 1 0))
      (.branch
        (.big [5, 6, 9] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 4, 6, 9] [0, 3, 2, 1, 5, 0] 5 4)
            (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 4, 6, 7, 9] [0, 3, 1, 6, 2, 3, 5, 0] 5 4)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 2, 4, 7, 8, 9] [0, 1, 6, 3, 2, 5, 0] 5 4)
            (.big [0, 1, 2, 4, 5, 9] [0, 2, 3, 4, 1, 5, 0] 5 4)
            (.big [0, 1, 2, 4, 8, 9] [0, 1, 2, 4, 3, 5, 0] 5 4)
            (.big [3, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [0, 8, 9] [2, 1] 2 0)
            (.big [0, 1, 3, 4, 5, 6, 7, 9] [0, 7, 4, 5, 6, 3, 1] 7 2)
            (.big [0, 3, 4, 5, 6, 7, 8, 9] [6, 0, 4, 3, 2, 7, 5] 7 1)
            (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [3, 7, 9] [2, 1] 2 0))
        (.big [0, 3, 4, 5, 6, 9] [0, 2, 3, 5, 4] 5 1)
        (.big [3, 6, 9] [2, 1] 2 0))
      (.big [0, 3, 4, 5, 9] [0, 2, 4, 3] 4 1)
      (.big [0, 4, 5, 9] [0, 1] 3 2))
    (.big [0, 3, 4, 9] [0, 3, 2] 3 1)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart59 :
    extTreeNineAffinePart59.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0, -1]`. -/
def extTreeNineAffinePart60 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.big [4, 5, 6, 9] [1, 2, 0, 3] 2 0)
      (.big [4, 5, 6, 9] [1, 3] 2 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [4, 5, 6, 9] [1, 2] 3 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [4, 5, 6, 7, 9] [1, 2, 3] 4 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
          (.big [4, 5, 6, 7, 9] [2, 3, 1, 4, 0] 4 2)
          (.big [4, 5, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 4, 5, 6, 7, 8, 9] [4, 6, 3, 5, 0, 2, 1, 4] 6 1)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 2, 0, 8, 7, 4, 3, 1, 5, 9, 0, 2] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [0, 1, 2, 6, 0, 6, 3, 7, 5, 2, 1, 4, 9, 2, 6, 9, 8, 1, 2, 8, 2, 3, 7, 2, 6, 2, 5] 7 6)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [0, 5, 7, 6, 1, 2, 4, 8, 0, 4, 9, 4] 9 3)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [2, 0, 6, 8, 5, 4, 3, 1, 8, 7, 2, 8] 7 3)
          (.big [0, 4, 5, 6, 7, 8, 9] [6, 4, 0, 2, 3, 1, 5] 4 1)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [5, 2, 0, 6, 3, 8, 5, 4, 1, 7, 6, 0, 2] 6 1)
          (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [4, 5, 6, 7, 9] [1, 4, 2, 0] 3 2)
        (.big [4, 5, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [4, 5, 6, 9] [1, 3] 2 0))
    (.branch
      (.big [0, 6, 9] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [0, 6, 7, 9] [2, 3, 1] 3 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [4, 5, 8, 9] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 7, 9] [2, 0, 3, 4, 7, 6, 1, 5, 2, 3, 6, 7] 5 2)
          (.big [4, 5, 8, 9] [1, 0, 3, 1] 3 2)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [4, 5, 7, 9] [1, 0, 3, 1] 3 2)
        (.big [6, 7, 9] [2] 1 0))
      (.big [4, 5, 6, 9] [3, 1, 0] 2 1)
      (.big [4, 5, 6, 9] [1, 3] 2 0)
      (.big [5, 6, 9] [0] 2 1))
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineAffinePart60 :
    extTreeNineAffinePart60.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0, 0]`. -/
def extTreeNineAffinePart61 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 9] [1] 2 0)
      (.big [4, 5, 6, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 9] [1, 2] 3 0)
        (.big [4, 5, 6, 7, 9] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 5, 6, 7, 8, 9] [0, 6, 3, 4, 5, 2, 1] 6 2)
          (.big [0, 1, 2, 3, 4, 9] [0, 1, 2, 5, 3, 0, 4, 5] 4 1)
          (.big [0, 2, 5, 6, 7, 8, 9] [0, 4, 3, 6, 5, 2, 5] 2 1)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 6, 7, 9] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [3, 1, 2] 1 0)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [5, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [5, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 4, 6, 9] [0, 3, 1, 2, 5, 0] 5 4)
          (.big [5, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [5, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 4, 7, 9] [0, 2, 3, 5, 0, 4, 1] 5 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 7, 8, 9] [0, 1, 6, 3, 2, 5, 1, 0] 5 4)
          (.big [0, 1, 2, 4, 5, 6, 9] [0, 5, 2, 3, 1, 0, 6, 0] 6 4)
          (.big [0, 1, 2, 4, 8, 9] [0, 1, 4, 2, 3, 5, 0] 5 4)
          (.big [0, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [0, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 4, 5, 9] [2, 0, 1, 2, 5, 3, 1] 4 3)
          (.big [0, 4, 5, 6, 7, 8, 9] [1, 3, 2, 0, 4, 6] 5 4)
          (.big [0, 7, 8, 9] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [0, 7, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [0, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [0, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 2, 4, 5, 6, 9] [3, 0, 2, 4, 5, 4] 5 1)
          (.big [0, 7, 8, 9] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3, 5] 4 3)
          (.big [0, 4, 5, 6, 7, 8, 9] [0, 1, 2, 3, 4] 6 5)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [0, 4, 5, 6, 7, 9] [0, 1, 2, 3] 5 4)
        (.big [6, 7, 9] [0] 2 1))
      (.big [0, 4, 5, 6, 9] [0, 1, 2] 4 3))
    (.big [0, 1, 4, 5, 9] [0, 1, 2, 4, 3] 4 1)
    (.big [0, 4, 5, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart61 :
    extTreeNineAffinePart61.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0]`. -/
def extTreeNineAffinePart62 : ExtTree :=
  .branch
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [4, 5, 9] [1] 2 0)
      (.big [4, 5, 9] [1, 0, 2] 1 0)
      (.big [4, 5, 9] [2] 1 0)
      (.big [4, 5, 9] [2] 1 0))
    extTreeNineAffinePart60
    extTreeNineAffinePart61
    (.big [0, 1, 2, 4, 9] [0, 1, 2, 3] 4 0)
    (.big [0, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart62 :
    extTreeNineAffinePart62.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart60
    check_extTreeNineAffinePart61
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]`. -/
def extTreeNineAffinePart63 : ExtTree :=
  .branch
    (.big [2, 3, 9] [1, 2] 1 0)
    extTreeNineAffinePart59
    extTreeNineAffinePart62
    (.big [0, 1, 2, 3, 9] [0, 1, 2, 4, 3] 4 1)
    (.big [0, 2, 3, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]` is correct. -/
theorem check_extTreeNineAffinePart63 :
    extTreeNineAffinePart63.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart59
    check_extTreeNineAffinePart62
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0]`. -/
def extTreeNineAffinePart64 : ExtTree :=
  .branch
    (.branch
      (.big [2, 3, 9] [1] 2 0)
      (.big [2, 3, 9] [1] 2 0)
      (.big [2, 3, 9] [1, 0, 2] 1 0)
      (.big [2, 3, 9] [2] 1 0)
      (.big [2, 3, 9] [2] 1 0))
    extTreeNineAffinePart58
    extTreeNineAffinePart63
    (.big [0, 1, 2, 9] [0, 1, 2, 3] 2 0)
    (.big [0, 2, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0]` is correct. -/
theorem check_extTreeNineAffinePart64 :
    extTreeNineAffinePart64.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart58
    check_extTreeNineAffinePart63
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 1]`. -/
def extTreeNineAffinePart65 : ExtTree :=
  .branch
    (.big [0, 1, 2, 9] [3, 0] 2 1)
    (.branch
      (.big [2, 3, 9] [1] 2 0)
      (.big [0, 1, 3, 9] [0, 3, 1] 3 2)
      (.branch
        (.big [0, 1, 4, 9] [3, 0] 2 1)
        (.branch
          (.big [4, 5, 9] [1] 2 0)
          (.big [0, 1, 5, 9] [0, 3, 1] 3 2)
          (.branch
            (.big [0, 1, 6, 9] [0, 3] 2 1)
            (.big [0, 1, 6, 9] [0, 3, 1] 3 2)
            (.branch
              (.big [0, 1, 7, 9] [0, 3] 2 1)
              (.big [0, 1, 7, 9] [0, 3, 1] 3 2)
              (.branch
                (.big [0, 1, 8, 9] [0, 3] 2 1)
                (.big [0, 1, 8, 9] [0, 3, 1] 3 2)
                (.big [0, 1, 2, 4, 5, 7, 9] [5, 2, 3, 4, 0, 6, 0, 1] 6 4)
                (.big [0, 1, 8, 9] [0, 1, 3, 1] 3 2)
                (.big [4, 8, 9] [2, 1] 2 0))
              (.big [0, 1, 7, 9] [0, 1, 3, 1] 3 2)
              (.big [4, 7, 9] [2, 1] 2 0))
            (.big [0, 1, 6, 9] [0, 1, 3, 1] 3 2)
            (.big [4, 5, 6, 9] [1, 3] 2 0))
          (.big [0, 1, 5, 9] [0, 1, 3, 1] 3 2)
          (.big [4, 5, 9] [2] 1 0))
        (.big [0, 1, 4, 9] [0, 1, 2, 3] 1 0)
        (.big [0, 1, 4, 9] [0, 1, 2] 3 0)
        (.big [0, 4, 9] [0] 2 1))
      (.big [0, 1, 3, 9] [0, 1, 3, 1] 3 2)
      (.big [2, 3, 9] [2] 1 0))
    (.big [0, 1, 2, 9] [0, 1, 2, 3] 1 0)
    (.big [0, 1, 2, 9] [0, 1, 2] 3 0)
    (.big [0, 2, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 1]` is correct. -/
theorem check_extTreeNineAffinePart65 :
    extTreeNineAffinePart65.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeNineAffinePart66 : ExtTree :=
  .branch
    extTreeNineAffinePart39
    extTreeNineAffinePart52
    extTreeNineAffinePart64
    extTreeNineAffinePart65
    (.big [0, 1, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeNineAffinePart66 :
    extTreeNineAffinePart66.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeNineAffinePart39
    check_extTreeNineAffinePart52
    check_extTreeNineAffinePart64
    check_extTreeNineAffinePart65
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeNineAffinePart67 : ExtTree :=
  .branch
    (.big [0, 1, 9] [2] 1 0)
    (.branch
      (.big [0, 2, 9] [2] 1 0)
      (.branch
        (.big [2, 3, 9] [1] 2 0)
        (.big [0, 2, 3, 9] [2, 3] 1 0)
        (.branch
          (.big [0, 4, 9] [2] 1 0)
          (.branch
            (.big [4, 5, 9] [1] 2 0)
            (.big [0, 4, 5, 9] [2, 3] 1 0)
            (.branch
              (.big [0, 6, 9] [2] 1 0)
              (.big [0, 6, 9] [2, 0] 2 1)
              (.branch
                (.big [0, 7, 9] [2] 1 0)
                (.big [0, 7, 9] [2, 0] 2 1)
                (.branch
                  (.big [0, 8, 9] [2] 1 0)
                  (.big [0, 8, 9] [2, 0] 2 1)
                  (.next .ellipticE₈ [] [9, 0, 1, 2, 3, 4, 5, 6, 7, 8])
                  (.big [0, 8, 9] [0, 2, 0] 2 1)
                  (.big [0, 8, 9] [0, 2] 1 0))
                (.big [0, 7, 9] [0, 2, 0] 2 1)
                (.big [0, 7, 9] [0, 2] 1 0))
              (.big [0, 6, 9] [0, 2, 0] 2 1)
              (.big [0, 6, 9] [0, 2] 1 0))
            (.big [0, 5, 9] [0, 2, 0] 2 1)
            (.big [4, 5, 9] [2] 1 0))
          (.big [0, 4, 9] [0, 2] 1 0)
          (.big [0, 4, 9] [0] 2 1)
          (.big [0, 4, 9] [0] 2 1))
        (.big [0, 3, 9] [0, 2, 0] 2 1)
        (.big [2, 3, 9] [2] 1 0))
      (.big [0, 2, 9] [0, 2] 1 0)
      (.big [0, 2, 9] [0] 2 1)
      (.big [0, 2, 9] [0] 2 1))
    (.big [0, 1, 9] [0, 2] 1 0)
    (.big [0, 1, 9] [0] 2 1)
    (.big [0, 1, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeNineAffinePart67 :
    extTreeNineAffinePart67.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type affine `E₈`. -/
def extTreeNineAffine : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 9] [1] 2 0)
      (.big [0, 1, 9] [1] 2 0)
      (.big [0, 1, 9] [1, 0, 2] 1 0)
      (.big [0, 1, 9] [2] 1 0)
      (.big [0, 1, 9] [2] 1 0))
    extTreeNineAffinePart1
    extTreeNineAffinePart38
    extTreeNineAffinePart66
    extTreeNineAffinePart67

/-- The certificate for the one-vertex extensions of type affine `E₈` is correct. -/
theorem check_extTreeNineAffine :
    extTreeNineAffine.check (repRows .affineE₈)
      (ExceptionalType.rank .affineE₈) [.ellipticE₈] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineAffinePart1
    check_extTreeNineAffinePart38
    check_extTreeNineAffinePart66
    check_extTreeNineAffinePart67

end Cluster.Quiv
